import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x25c452335cc52c12d4d7135c0d6f626c449112844b119845562683e30ff496f2d0496a25a43ac0bec2fc24ec3000c5c30726f8247270c243090824126e023f26d423e26cc063019013204bc12e258c96204b096104ac95f1c8c7240d7c6ad146c58c0670227088c21f03fc0fd14740f9 else 0x217c85a3aa87f13278c9d3a7c7f432cccb21fb8ea83a987f03270f1b32a8e9e2fb47b93cb07bf2fe0bf737ccdf11ef4bec2facf1937acaed3bfc7222bacdea2b18de82b84e9b36ed8b762745552674567155c55e16a05a516909d016809ca35e459f27258ab627094a13ec4f113cc972) else (if page < 3 then 0x1d9112a4bc52a84bc85b449992af14fd08514e12ad14f9084499126163ad8d962e58a1424c47611dc48711f847a42c115e63618cc63118a041ac40a102c41b104907f10d843545691620ec11604575158455d15644b837344bd11e41dd0a50a2c28901d817a63298c362e18ad6278858 else (if page < 4 then 0x4f5d2354738c0e305d1c830691cc303541630651cb30591c730311ca47254042c78b1b4f24b1c4f558f563718a4230924d4c548de4c588df4c518851f847e248b87fa4bf12204cc52254d7522c1fe522b4cc12244ad51bb1f091ba1f0d1c146e11c04c6063b1d3876744b4761449d2ae else 0x4cd190664118f763c18de63458c86298ef73c1131c3c053233c0d31b3c093194c793214c693204c74e683b04ebb52b8ec04f6cd963910e49392190363d98ef63758d0631d8bd62cd8a534c8d34351cd3c34dd3ea4fad2544fa4ccf3334cdb48cccdd48d8ce048e8ccc50b8cde48dd232))) else (if page < 7 then (if page < 6 then 0x16f169716e55c45a515c25a045465a08544564158f59f958e1234083410503051ed03840f547840fd479643190864158f863c98e063498b562a0f484d30f523d40f4e3dc8f6a50c0f6f52c4f733dacf71642d90763c58df63258a74ce0f273c99344506149f6428f0f3c413355029492 else 0x5cbd75f58e4bbb2f28bbc2f18bc1590cb352d8974d5d2cb5e5d257482990a6529c4a6b2cc573f2cb171b2cb572e5c5971526b09a726a49e357489e257449e7278572d57389e55ca97292548985568d5a226115a1261d5a02619718567d5ef1a086851a4868b1df167f5a5477a59ed67a) else (if page < 8 then 0x5b5976e3ca4f385b0cf393cdd75c5b08f3b5b1975e3ce97965eb0ef93c2d6b23c356b95ac56b65abd6b85ac16b75ad0e823a14e843b197365e757355cc8dab36a4e565c8d7955c8971f5e2566b35b0d8b362978c3624d885948c66319cc7c31ccce8597565c33a565f5978ceb5cc165b else (if page < 9 then 0x5fad8225fa92a04a6968d5a3168f5a2d7dc5a397db6085274607d81e594d203481520a59951ad46811a3475517857e510144291055f557e45f497d042fd5d943055d85f950c0575d7e142315a9423d5a85f5908e569d7d33fdcff53fc577b3d6cf573ded76b3e0cf7c5db579f5da4f84 else 0x60714385dd981a503541e5d857625d8141f5d9580f5d91763618d4034f914005d157445fe17425fd57435fd96ed4e7d3a04d4936d4d9d6d8604d36b60c98114db16db60cd81260c533b4d258084d2d6cc4d216c8602d82b60e58094c912ea4b792e44b7d2e15a853095a817ec5a8969f)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x542950754115055ee984254417bb61117bf61198435ec54ce5ecd4cc5ec14cd60f983f52f54c0530d4be53054bf53094a652cd7a252d57a460d57a360d94a15e6182d60b977a51a946f51b148151fd4865e0548261814835dfd86a508943350d54375dcd7755ddd43450d977250e5778 else 0x5fed15444517e0427d7cf41c17ca40017c13d757b73bed79c3a3d79436d97855d98c8d5d60bd85d1cb395cf0a805ca09ad5c4c9591a89692160d679144590d64399106445912645191564595575559555555155b5f2d7cc613d8505f3985161c987b5f015465511543550553f61bd7b6) else (if page < 13 then 0xf183c54a343c40f0c3c23f543bf0ef03bb0ee83b90edd62e51f13b44d891724598eb73ad8d7e2f78b572d0cb272c94b182bbc9db556587f552187d543187c531d87a61e54a961e149a61c147761b542861a540f61793e861393ad61213574cf18374bb58294a9981d4975810485d807 else (if page < 14 then 0x30e8c3130bcc2c308cc212e90ba02e78b942e40b8f2e2cb882e10b802ddcb6e2d98a472918a4128dca3328c0a292898a1628389f927cc9ed24dc93624d093024bc92e24b492a24a0927249492424844d713584d54e244d413484d1133cfd613304c913204c613144c40f243c80f1d388 else 0x4dd12cb4b1d2c54a0d2824a0127c49e11f047bd1ed47951e047611914629186460517d45f1179419d066418d05f417905d416cfc33edcfb33e98fa13e64f963e24e7439c8e6d39b0e6a399ce653990e623984d9e3674d9b3668d99365cd953650d923644d8f313cc4d3128c433100c3c))) else (if page < 18 then (if page < 16 then 0x13404c712fd25735988eb35808dd23443780db436110d042c0d644a812744940d6842712ac49b1248490085021110f443210a80eb03a43c10ed03b30368209092422408842100828208081813303640d60a481810a0823b085820b05b812203bc0dd651992d64a14d1511d4434de9379 else (if page < 17 then 0x563157c55a4d8636152725244d84523cb5445c540750149df42ed3d926093cb525140c4f713ce45ad16945a125146dd1b6486d21946c905c41650582d38d7c3c70d7a3c60d572ac4aaf2f9cbe62a20c9a3264a99247c8d81aac0001ed47eb124448f10ac42914793373c888001f247c7 else 0x5aa56595a696995b1d68458f16115ebd63558cd67559cd6dd5b556305b2d6c558bd6c159d167259b966d578977d5bc16ef5931647590166a598965a58ed661596165656fd5bd591963d5611582560163458c962c57ed5d357195c556f95bc56e95a45649591560d57f57315c056d959e)) else (if page < 19 then 0xe455f61144689299c2521a6c8965ab8d2c0c90bbd5e4987660997535d5580561998645ce57ed61658585c957dd614d8676169857615580060f1802609183a600582360e17f45fcd7f05fc57525e3d74f5d4177c5d057405d6d75a5cf57685d9d73e5d6570a5c257065c156ad5ab16a5 else (if page < 20 then 0x51251f54df92e05d5c0d72f40a5621ac1d6100c8544a111943258d9f31d0f3d1f054d33a011dc57b0fc432dcba75874a7358791e20d98ff018e15e00f503f311c4c3723fc686346c47031d52f034d8c2b576c6934100d8e3640a4a39dc69439d855b4c88a7b5d1946b51b401b05052e5 else 0x24fca750ca8b795188fd154351ae2b95022583485e118499a2d9521423d4306444cf25585cd25578c1d83398f150910bc055c137534c0d351618b9819987b100303875164ecd1da09765580b2000a8cbf2649624262538a2c7d3421a78bfe2b9c3fc3f6d7f911502a058682e24b30c52))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x12f405c065143a4f093d04f20e5b3a34a7e1f5091c24689191fa47b31ec8f163c50db44cad32d4a952164ead3ac551d50b6515944650d942650594064fd93e64f593964e193364c993164b192b649c05038f43ed0a94e5e1fa083723dca7c53dc9414ca881a2094ada41c484936a8aa0 else 0x334c1d74a8528a0288565440cff2487537119d04381a695c144206992680bc52dcd623300551226c09e016e1402508090a242090624089000df403200c403000b802b00a0026009443e0f4c0880aa82a2079c1e007781df07741e1078c1e807a41e2026c0930244090026809c02743a9) else (if page < 24 then 0x53e519530116102f1d5710cdd56a56202e90b591cd3284cc24798bb73f49589327cd2911e4b9d3704c1138ec5e106ad3df23e4c4c290d2c83914e4655b8b9756ad27937006631f587722b60ec2439cc063c9048e4354bf643a86640974d8d101c1c139fd47d19d95c756b4b93370cc38 else (if page < 25 then 0x2b7c66f515d10451352e65514fe53b39575158033802841dc5e08f46274ccce4ea43822aac9151f1109d57853c529b5106527120946883133f38d2e0d5ca9b3d1410f236c5643f9934708c111144355b200cca8725589432b991be34a8d9833056033f3159819e956c2f0cc24193c379 else 0xb1d0fa251432f105111031453f22ee8ba54e3d5e72aa13f82dec8a21134d643594d5c4decd5010149b14df04fd54f554054dd57e2ef960931a0db83550c6e368c17b239c7cf53f51d64a30bb10658c882c8d35c515831a43f947556345824f3c991114c91e57c450e21482b63425614))) else (if page < 28 then (if page < 27 then 0x4f742252f8c2694e4c6a14e9cfeb0f28fe30e2992961cd87e43fcf764e601442f3994743c159b4a50fe756b85692a54fa5350004a0a7897551c0c804c953171588dbc0ba970d5ee162221a085d225c62f53a869d3cd9394444883a2118053397cffa0c404f90c4429d0b203fa3c8c98a else 0x4a391d90028dc20af570457d11fd47f12db1e3ca77582910e5c0d4405bd4f0e5c056ff0df11b33e34f8b244cf8c41550534149626582d151454925b4969700557962b427957355c957a09581c843350c70b082cc432d7270c490eb43950e457f157b1f34c1248396361e6081f11f08ea) else (if page < 29 then 0x504cfdc3d8c4d84b5d1a41e802940d400475be96a433203f00418a8f0204d263ee432712e46770ae063347d1638535834f196ca4c05a0a4925316f619fd6a3292c78519f010846d15cb5594c032ed880e54f88120b351aa52f066d108144219e007b211011c4b3c2f14d6c4f24a6d1a8 else (if page < 30 then 0xec916020808051c4a3f2ebcbe81e84a531a1c3474a2152f55f4ea50b4845046600192eb9595349d65106c47a53e14478545551a522d59a293d53309e05533e7518c3e44d3119a952e199d29119a4d630130d390738462266551f08ac68a0b402c953f951d2a396fd197c1ca562c45c else 0xd4fbe19b89bd02a006943d8b29107910f517184743e036e09451a505603421e2410431c0cc64e9446d19acfab55e0b710bc953837bc68834e0d4301d03ee53a4ed03aac99628493903ec11802a44b68517433d3f195141e7c20e4e39392105c06701f007e20855a554a046c3de15b9)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x263c9491938ae20330aac0fecaaa052d0f34400402103014f0da93bc06f86293944e502508bda3934a5418d011813993c14efd3c43930938483506843485c91f7c68021d4b7a2f90d28196811a4b7019b34910ef047840d0e7d23947c81452dad0f413d80a919093ff01fcdd451550f5 else 0x3ec8b915a9863c18f863d3d4c7a40f748fa156532954c43d843a482038b95774e342912ead14f0b4cb6a20f90d02efc6324a255e51930a940984cd04244cd70734a5e5118ade2a9958a513cac72b1025a172caf65bf1516098104b2a9d2e741b01eb1614fc14c1cff454710df348c671) else (if page < 34 then 0x677953928e127b28bc0422e38b7e5664a842eccfa0398cdd72f210bd1944eb318b03253b64ed349f4d1159d93f519406573430d520c7d4524a1863f1914640356556b1e3068c33c0a4e2e8c2e3206ced63d9cbc451442fa07c508a4a1cbb521f02ce54e894b19490e0409064d5ba8246 else (if page < 35 then 0x6ed5ab26ffdb096ad9b127049b316d91c1d7069b7b6f61be16d51c0e6b99b726b89b2b700db496d29bbb69f99e667919e3685da7566f1a2668959516839a1a67f595469e9a1469e59be67dd97768019c166e9a8f66cd98a672d97d681595569559c5656da3b6835a0f654da0167959df else 0x756dd17752dcdf7115cd572ddd54750dc587151ce27371cd37215d3071d5d3d7235d6773a9d5571f9d6b71d1c8a7331d1e747dcfb73d9d48749dd5e73d1d6973f9cbe7419d207451d1a7141c417591ccf7209caf72f5c8b7129c427131c4b6cb1c336b1dc276c91c226d39b966da5b06))) else (if page < 39 then (if page < 37 then 0x7e31fab7fa9ffd81620077db20a1827a0a37cd5fed7fca03582cdf587d0609a7c09e0c79dde117699e3176c9ed978b9e0a7721da876f5e5f79fdead7985d9e78a1daa7bdde637bcdefd7c01f19792de6b7915e3b7c45df6787dda07ba5e217b29ec97a39e2f7b01ece7b09d5d7585c8c else (if page < 38 then 0x87ea26088622b08a0e27d8a4631c8b3a1f38dde2238f6e3768fb63b78a3219b850210f83fa13e838211f85ea18183da1b185b20f786aa118845616a85060bc82ee0db86fe1b586da19d838a1237efdf7580ddf227d4a0928235f9b7fe5f5a80220597d5206f829200d819df8e81a1f26 else 0x8fda2b98c6a2e1883e3df8b162a2883a1f98ac62558fd629f8b3e2f687ca2c38bce21e8a663458f762fd880e3438d0a1f087c63958e622f08be62d08eae1ce8f9e2e98b0a3cc8b223268f0a3e687fe2418bd23a98a263ce8b5e23c8a4238e8b262d18b322ee8b023e08a7a3ee8d8634a)) else (if page < 40 then 0x88d63b28e863d38a8e23b898e2728de635b8eb62848a0a2818efa3708cf63bc88ea3918f123908af632b8d1a1ef87aa38b8bd62858856216895a2048aaa365885235d8dbe3b88d221f78e3e2f7895235e8f1a3328ebe3bf874a3998eba3cf8c862b88b1e29b8c662ef8e923058f2e3de else (if page < 41 then 0x890e26e89c633b88f625189fa26f8a8625e8ab63c98dfa30c893636c8db63c088b23838e3637a890a32d8c8e27c89ee21c89e621088362258a8226c879227a8e7e2b58eb22bb8caa1ed8f163cd879a2da8baa2b287721d0873e1d78e261e58e1e3da8ab228b8f4a313876a3b18ed21e7 else 0x240289161c9))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x3e2b019619b5ac15c64501d0831a41e513157708810935f12f24419c3310a31ac10504604d0c50470920cb02e0170b21040690291000045c910f6d006e0cd61102b65a23e4d12a53cd15e69d6f902c4d806602d1db23410a07823611803b081 else (if page < 2 then 0x3e908c10804e1910bf12219e0190b70150870640940a73351a78982a80e63c902611102511501a0180a60fe09c1771e80d00d36a111f64804f08a06f05f0431030451100381170a005d0520622070a812915b09d0c907a0320e10e80f3197053 else 0x6093cb2fe0a50e43437614ca1be4f41832b609a5d60dc1e103602f2d827303314506069f1a54ce02a05403a19f0de07b0d120909918500c0d701607509b00202301c0090070890e706566605c0510ef1ea08e01e0210ae010080098031001061)) else (if page < 5 then (if page < 4 then 0x1f12a0900e50e210c0770680740b511e0db1c60f51955781e31520280c10e004c114024084040a420a10550d60c32380c00eb82500f0720b91582a707c03c06c1620580e313209e10713018d5ca05b18a25512c07104211d11c1e714701161a else 0xfa03406b1d04055a40d80962b902700d0bb16104a05900a1593cc0c21de0500761d209503719a1200f20d50c618c21e22024f2414c90793017a011a0e90c40670480f90130ac0be08d0032ed0080ad0051130a272403d0b61d607008b135282) else (if page < 6 then 0x18f1d90dd0b434f0000f80a42462a220505a1dd42b2260f705601b2ca1821dc2662ac2882890200932d606d1cc3260f10123241c23550491bb0d40ff0bd15610607d05e03500600e42977b08603003f14437d0aa06a0ba01407f0b30bc082073 else 0xdf2f107e2d21802862b50220440d20cf2ba28b4190ab09713c0ca0391df10d0411b56911ab2020634a60c816908f16805704b00b)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xa58fe0cd600a8f205293abea53e55915054c57088100b0a2943aed9b1a8d0e84ae6d0f667fa207094b7198ee6510a64eb458957d82856e5426a9bc04c1270c49546141b87259037a else 0xa2682a8d75011a36047cca930f7a036d8f032c05ec6d59ed1c3cf88a8251e73c413500a92bd4c9e8d65dd262d3c15bdc6a420139192b2d1f04eeac0ccab714128a0a99a2b31b1ae6) else (if page < 3 then 0x3d442af429a519b5a33b415ed7ca188347a3d1a1a1711ca523464b38991797815c21c850d1b4090624bacd3a83c9ce25072b289346fdc22261e7e8116522323a53746e71bd040084 else (if page < 4 then 0xac18f47a3d1cfe2779b868de5a321492c1a345e8f47a36f68e2e43481b1f8bb693ec88ebd1286fab17a68f47394d38a47592f6653e5fcc68c2da311e448f86d1c884d1670cb5d8df else 0xd1e8f4792d1e8f47a3d1e8e03a3d1b4468ce17e8f46c8d1bf895a3d1e8f47a3d19e747252e3d58ac4d1c63460228e8ccee984e8cd2530ce8f1cfad1814627d67d54521f2ae8f461c))) else (if page < 7 then (if page < 6 then 0xd1e8f47a3d1e8f47a330e8f47a3d1e8f47a3d1e8f47a3d1e8f0b83d1e8f47a3d1b5267a3d183b463a24e8e5ed9d1d5b47a3d1bbb47a3d1e8f47a3d1e8f47a36168d554ad1e8f47a3 else 0xd1adf47a3ad68f47a3d1e8f19a3d1e8f47a3d1e8f462ac568f47a337e8d4e36d1e8f47a3511e3462d1e49b47a3208f5e3a3d1e8cf7a3bfe8d9b21d1b2b47a3d1e8d39a35adb3479e) else (if page < 8 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1a2b466061e8c6ba377e8d61a3c7cb2e76b03e8efda3d1c1347a3d1ca7473cd1e8f4762d1e8f47a3d1bcf47a3d1d7747a3 else (if page < 9 then 0xd184b47a3d1e8f46e0d180f4606d1e8f47a3d1e8f47a3d1e8f47a3d1dc747a3d1e8f471fd1c8347a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8d3da32668eeba3d1e2747a3 else 0xd1e8f47a3d1e8f47a3d1e8f47a35668f47a3d1e8f47a3d1e8f47a3d1dab47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8d93a3d1e8f47a38f68f47a3d1e8f47a3d1ddf462ed1e8e3ba3)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xd1e8f47a3d1e5e6fa3d1ad339a3d1e8f463ed1e8f4769d1e8f466d6c68c21a3d1ddb47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3cb68ecf68d1e7747a3d1c0347a3 else 0xd1af747a3d1e8f47a3d1e8f47a3d1e8f43a3d1e8e1ba3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f46add1d9347a3d1e7f47a3d1e8f47a3d1db747a3d1e8f47a3d1e8f47a3) else (if page < 13 then 0xd1e8f47a3d1e8f47a3d1e8ce1a3d1e8c59a3d1e8f47a3d1e8f47a3d1d87475ed1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8e35a3 else (if page < 14 then 0xd1e8e93a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a31868f47a3d1e8f47a3d1e8eb9a3d1e8f47a3bde8f47a3d1e8f47a3d1e8f47a35d68f47a3 else 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3))) else (if page < 18 then (if page < 16 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8cffa3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8c1f2e5f68cd7a3d1e8f47a3d1e8f47a3 else (if page < 17 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3b968e9fa3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f2ba3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8e77a3d1e8f47a3 else 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3)) else (if page < 19 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e1f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3 else (if page < 20 then 0xd1e8f47a3d1e8f47a3d1e8f46b6d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f460ad1e8f47a3d1e8c23a3d1a9b47a3d1ae239a3d1e8f47a3d1e8f47a3 else 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0xd1e8f47a3d1e8f46f019e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3 else 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f463bd1e8f47a3d1e8f473ad1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3) else (if page < 24 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1acb47a3d1e8f47a3d1e8f47a3d1b3035a3d1e8f47a3d1e8f47a3 else (if page < 25 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1b0347a3d1e8f47a3d1e8c2ba3d1e8f47a3d1e8d7fa3d1e8f47a3d1e8f47a3 else 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1a3b47a3d1e8f47a3d1e8f47a3d184f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f465bd1e8c73a3d1e8f47a3))) else (if page < 28 then (if page < 27 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8cbba35468c1ba3d1e8f47a3d1e8f47a3d1e8f17a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3 else 0xd1e8f47a3d1e8c19a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f4618d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3) else (if page < 29 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f4707d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3 else (if page < 30 then 0xd1e8f47a3a768f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8d73a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3 else 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f4719d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3 else 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8dbba3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3) else (if page < 34 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3 else (if page < 35 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f466ed1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3 else 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3))) else (if page < 39 then (if page < 37 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3 else (if page < 38 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3 else 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3)) else (if page < 40 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3 else (if page < 41 then 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3 else 0x39747a3))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x1d406a033012ea0330128057a80f406a033f406a03300acc816407201d00d00660220095980dc06a033e603701a80cfb01b80d40672f094cb80dc03e01800bc0540260074b815c03e01800bc0540260074b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b42532c03600f006002d01500900192c05601b007803001680a80195a06d0168097680f405a02bda02d0158097d01680ac04b2a05501a807402c01580880152803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a007002901300900112805401a007003001480980112805401a0070030014809001152069014809e9c06e027003e701b80bc04fb80bc04e007a7014809c00f9c052027003e701b80a404fb80a404e007a701780a404f780a404e007dc05e029013c9014806401600a004a02200249014806401a00b004a0220025280d404a005d405a025002d280a404a005a501a80a404b9406a029012ea02901280169405a029012da0290128017501680a404be40b203900ccc81640720199902c8064013320590108066640b201900acc81640320178b02580ac03600c005c0240069702b805c00f2e03700b801f700f805c00f2a05500a80165406a015002d501a807402ba807402a005,0xf210ef30ec60e980e6b0e070dd80daa0d7d0d670d030c9f0c3b0bd70b730b5d0af90a950a660a380a0a09dd0979091508b1084d07e90785072106f206c3069506680639060b05dd05b005810554052704c3045f0430040303d403a50377034a031b02ee02c1029302640235020601d701a80144011500e600b9008a005b002d0000) else (0x50018008002080f807003001050018008002080f00700300105f81fc07e037fe03f01b807efc07e037017ff01f80dc05ffc07e03b01bff02080fc03f7e04101f80bff810407e02f8203f017807efc08203f01bff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec05f0407e03b01bfd01e80d405be80d405a01dbd03e810407bf408203d00ede810407a02dfa04101e80b6f408203d01afd02080f406b0407a03500ec101e80d405be80ec06a02dfa04101e80ee080f4076035b903c80e40537207902080e7c8104072019f204101c80a6e40f203901af901c80d4053e408203901af901c80dc053e408203901bf901c80dc06b37097cdc2533605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d8070037019009802d3605b01d807c03801b809802d6e07701b805edc07e03700bf701f80dc02fdc07e037013f701b80cc02fdc06e033013f701f80dc067f80dc066017fc06e033013cd425b35094cd016807401e00e006a0320124d016807401e00e006a03200a4d016807401c00d406402400a4d016807401e00e006a02400a5a80d4066025,0xd7b0d170cb30c840c560c270bf90bcb0b9d0b6e0b400b120ae30ab50a870a590a2b09fd09cf09a109740945091708e808ba088b085d082f080107d407a607780749071a06ec06be068f06610633060505d705a90593057d051904b5045103ed0389035a032b02fd02cf02a102730245021801eb01d501bf015b00f70093002f0000)) else (if page < 3 then (0x3c81640ae019f205902b8127c81840b2057f205902b8157c81dc0b2057d702c815c02f7c0b2057029f903a81640abaa05902a8057540b2055022d902a811402baa05d02c8156e81640aa015ba05902a81174c0e6055029e9816c0aa053a785369e141a784be9e129a703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ea703380dc05e027812808c00ede05f027811f7817c09e04ba685069a137a684d69a129a603300d805c0280134094044a603300b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800cda05d02681176813409600dba04d02580376817409a04bcf065813c0974a035016809c04c02581080159606b027812f2c0b604f025e5813c09a04bd604f026812ed813c09a04bf206902c8127240b2049004e481a40b2049c902c8144093920590248117240b2049023e3815c08e007c7027811c00f4406201900a804802281080098a04d022801682137a084d68212fa084b682129a0030008203e01e00e0060020,0xd4e0d200cf20cc40c960c680c390c0b0bdd0bae0b7f0b510b220af40ac60a970a680a520a3c0a260a1009ac094808e40880081c07b8078a075c07460730071a070406a0063c05d80574051004e204b404860458042903c5039603670338030a02dc02ae027f0250022101f201c301940165010100d200bc00a60090007a00640000) else (if page < 4 then (0x7f03881bc0cfc40de06b027f681f40da04dfa06d02680b7e81b40ca02dfa06d0328137b40e206d016f681c40da04de206d02680b7b40fa071036fd03881b405bf40e206d026f1036819405bc40da065026ed035813405bf40da06b026f103681ac09bf40e206d035f903881a4053e40d2065014f903881a40cbe40d2067014f903881a40cf610a7d8428361094d801c008003081780b80500107081840b2051e103081740b3840ba059010f081840be059c205f02c80870817c0ba059af845ebc0de030017c0b4056027007abc0de03f01800be05a02b007b7c0fe05f027ff02f813c03fbe07f02f815ff817c0ae04fdf03f817c0b7fc0be05b027ef81fc0c205fdf030817c09f840be04f00fff030817c09ffc0c205f02de102f816c09fba07d02e8157740ba055026dd02a813403bf40ba055026e102e813403bf40c205d026dd02d815409b840ba05b026c081e40c2059ac03600c005902b0150090018f20590248067c81840b2019f206102c8127c81640aa019f205902a8127c81840b2055,0xc070bd90bab0b7c0b4e0b200af20ac30a940a660a370a0909db09ad097f0951092308f508c70899086b083d080f07e107cb07b5079f073b070c06dd06af068006520624060e05aa0546051704e904ba048c045d042f040003d103a303750347031902ea02bb028d025f0231020301d501a70178011400e600b8008a005c002e0000) else (0xfe07d03d816ef2171bc8586f214fbc8536f2141bc84def2135bc84a6f00f804001e40ec07403400e3e40f205901cfc81e40d2059f206902c80e7e410207902cc081e40b20398103c81a40b3e40ea05901cf903a81a40b30207903a8167e40f207702cf903b81a40b30207903b8167c81dc0ea059bb03d80fc07703901980ac036f703c81dc06fe40ee06701bfb81fc0f2077fe07903b80dff81e40ee067ba03d00f807503901900a8034f207503280d7e81e40ea035f207503980d6e2161b8853ee214db88506e2137b884d6e212fb884b6e2129b802000e206e03601a00a0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030f103881b40d3e207103781a7881bc0da051e206f03681a7bc0de04f017ff037813c05ffc0de067017ff037819c09ffc0de06b017ff03781ac09fde07103780bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0ce04f,0xba80b7a0b640b4e0b380b220b0c0af60ae00aca0a660a370a0809da09ab097c094d091f08f108c2089308650836080807a407750747071806ea06bc0658062a05fc05ce05b805a2058c05760560054a0534051e050804a4044003dc0378031402e502b60288025a022b01fd01cf01a101730145011600e700b9008a005c002e0000)))) else (if page < 7 then (if page < 6 then (0x6b826412e017d705b826412f32097043805f5c132097043eb827c1320979f04c825c10f720b504c82575413209500aea82d41320959904a821402baa09904a8216d4132095042ea82741320959d04c825410b9c0ae04f023c11408600762029012808c04402140090104081e40830207903081060208103c81c6040f2071020c081f40f20418103e81e40e30207f03c8106040fe079038dfc2f37f0b8dfc2c37f0a7dfc29b7f0a0dfc26f7f096dfc2537e04001fc0f4076037017807d7e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe076037017807dfe07f03780fff81dc0be03fff03f81dc0dffc0ee06f01fff81fc0f6077fe07b03b80fe040fe05f01fc081fc0de03fbe85e6fa171be8536fa141be84d6fa129be03f010007d03d01d00d805cbe03f010007d03d01d00b803cbe03f010007d03a01b00b803cfd03e81d40bbfa07d03a81b7f40fa07b03adec2eb7a07d01f00f607203501680757a07d01f80f60720350168075f607f03d816fec0fa07b035fd81f40f6073,0xc8f0c600c310c020bd30ba40b750b460b170ae80ab90a8a0a5b0a2c09fd09a70951092108f208c2089308640835080607d707c107ab0795077f07690753073d0727071106ad064905e50581051d04ee04c0049104630434040603d703a80392037c03660350033a032402c0025c01f801c9019a016b015500f1008d005e002f0000) else (0xbf05782ac14ffa0ed05e82b7b01780b005682a814808cbc05802b41540a404600b3b01780b005682a814802cec05802b41540a404600b3b01780b005682a811802cec05e02c015a0a404600b3b415a0a5046f502e81580ab0510228055d60af05580afac1760af055f582ec15a0abaf05682ac057d60af05682aeec15e0ad055dc02c01520a60520220051d00b005482981480880147402e01600a90530220051d00b805802a41480880147482e4152029e905c82c4153d20a905280a7a41720a9052dc82a414e029e905c82a414fd20a90538296e41520a7052f302d815c0a8053828804dcc0ae054029c1440860137302d815c0a7051021804d6e0a7043809f9c16e0a7043d7829c10e027e7057829c10f6e0af053809ea414e087013f382dc1520a7b7054829c10f5e0a9053809f9c15e0a9053db82bc1520a7e405a02a014a0a20420092d414a085012f282b414a085b5056829410b520a50428097941520a5042da82a414a025b5054829410b5a0a905280979415a0a9052d682a414a085d805c028013209604a02236014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c02801320940440062e413209500cdc8284132095b9050826412f3209704a8066e413209704ad0826412e095,0xecc0e9d0e6e0e180dc20d6c0d160cc00c6a0c3b0be50bb60b870b580b290afa0acb0a750a1f09c909730944091508e608b708880859082a07fb07a5074f06f906ca069b066c063d060e05df05b005810552052304f4049e046f0440041103e203b303840355032602f702c80272021c01c60170011a00eb00bc008d005e002f0000)) else (if page < 8 then (0x3fc1820bf04fff830417e0affc06002f41740b404e00f3f417a0ad01efe82f415a09dfd05e82d407b7a0b505680f7f417a0b5056de82d415a09dfd06082f407bfa0c105e8277f41820bd056fe82f417603dfd05e82ec16bfa0c105e82efe01800b905b02d0150038b90548264073f20b905482670417209901cfc8304172099c105c82a4133f20b905a8266e416a0a904cfc82e416e099b905b82a4133820b905b8266e416e0b504cfb02e016e0b2053025806dec0be05c02dc14c09601b7b02f816e0b2053025806d720b705380dfdc1720b7053fb82fc1720b7bf05c82dc14f720b7059829fd01780b805a82c8128034f405e02e016a0a404a00d2e416a0a501afa82e416a0a5f505e82e416b7a0b905a8296e416a0b3052de82e416a0b3f205d02d81680b3051024bc81740b40598288124032f305b82cc067760b705980cfcc1760b7059f982d4166033bb05a82cc067dc0be05802bc1540a60475f02c015e0aa053023805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e01757829c11e02fef057829c11f7e0af053823ebc15608f017f782bc15608fbf05782ac11f5e0ab05380bfbc15e0ab053d782ac14e08f,0xde20db30d840d2e0cff0cd00ca10c720c430c140be50bb60b870b580b290afa0aa40a750a460a1709e809b9098a095b092c08fd08ce089f084907f3079d076e073f071006e106b2065c060605d705a80579054a051b04ec04960440041103e203b30384035502ff02a9025301fd01a701780149011a00eb00bc008d005e002f0000) else (if page < 9 then (0x1ee0d7069831fdc1be0d7069ef835c1a60c7f406e03601aa0d20620153d01b80d806a8348128054f506a831412bba0d50628257d41aa0d304aea834c18a095f506a834c18bba0d50698257741aa0d3062f9836c1ae0d3d706a834c0a7e60d706a834f6c1ae0d5069f703781a00cf065031811dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c18c08e0276f833c18e08fec06e034019a0ca0620133b01a00cd065031011804cec06e034019a0c40460133b41ba0cd026f5833c19604be806c03401920c60620223601a00c90630310110048e806c03401920c60440123a01b00d00648310110048e9068832418bd20d1064831fa41920c7062e8832418e0c5c9063821c08fce0c9063821f5c1920c7023eb832418e087e706b832418f9e0c9063811f3c1920c7043eb833c1920c7c9062821408bca0c90628217541920c5022ea832418a085e506a832418b9a0c90628117341920c5042ea83341920c580030417c0bc05c02800810006082f81780b00500102000c105e02e01600a00206082f41720b1fe06002fc1740b604f00fbf817e0ba05b02b813c03ebf05b82bc07ffe0bf05b82bffc17e0bb01fdf82ec15e03fff05f82ec15ffe0bf05d82defc1760b7057ff830417e03f,0xe810e520e230df40d9e0d480d190cea0cbb0c8c0c5d0c2e0bff0bd00ba10b720b430aed0a970a4109eb09bc0966091008ba088b085c080607b0075a070406d506a606770648061905ea05bb058c055d052e04ff04d004a104720443041403e503b603870358030102aa0253022401ce01780149011a00eb00bc008d005e002f0000) else (0x1fe0f1077833fc41de0eb037f883bc1d60aff107783ac19ff80f007683a81c80cc03676833415a06dfd076833415bfa0ed07282b7c41da0cd056fe83c41da06dfd07883b415bfa0f10768337f41da0eb056f883b41d60adfd07883b41d7f40ee07603ac1940aa0357c03c01d20e607202a00d1d20c905481a7e41d20c9054f883a41920a9f907883a4193d20e506482a7c41d20e5064f4839c1920a9f1074839c1930007083781b80d80680283841bc0dc06c03401400608003841b80d806802800c1fc0e006f836819c09e02f7f837c1ae05fdf06b833c0bfbe0d7067827ffc1be0d7067ef836c1ae05fff06f836c1afbe0db06b833f841be0d702ff0837c1ae09fff070837c1afc20df06b833f841be0db06bfe03741b40d406602700b9fa0dd0668177f41ba0d5066fe83841ba05dfd070837413bc20dd0668177841ba0cd04efe83841ba0cdfd07083741abfa0e106e836f841ba0db066ec8324132059f606f03601ae0d2063015b781b00d7069031812c056f606f03601ae0d204b015bd81b00d7069031812c056f606f03601ae0c604b015bdc1ae0c704bef835c18e057df06b831c12fee0df06b831fdc1ae0d304beb834c18e097,0xdbd0d8e0d5f0d300d010cab0c7c0c4d0c1e0bef0bc00b910b620b330b040ad50a7f0a2909fa09cb099c096d093e090f08e008b1085a080407ad0757072806f906ca069b066c063d060e05df05b005810552052304cd049e046f0440041103e203b303840355032602f702c80272021c01c60170011a00eb00bc008d005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x8003f41f40f407603700f90007e83e81e80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fa0f506e82f7f41ea0ed06ec041fa0dd03ec041fa0dd05ec041fa0ed06ec041fa0f505ec041fa0f506efe83ec1da0ddff07d83ac177fe0fb07981effc1f60f305dfe83ec1d607bfd07d83ac177fa0fb07981eff41f60f306dff83f41f60dbf907482e40f30107c82e40f30107c83a40f3f20f505c81e7e41ea0e903cfc83dc172079f907b83a40f3fc0f807b83c81cc0b603b7b835c16e077f7073835c16ffe0f706b81dffc1ee0d705bff83dc1ce0d7f7079835c16ffe0f7079835ff41ea0d503afe83d41aa0b5fd07a83941abfa0f50798356000f107703b01d00d00587883b81d80e806802c00e10007883b81d80d005801c2000f107603a01a00b00384041e20b1038f883a41620718083c41da0718083c41da0b1f107683a40e30107883b41d3e20ef07481c7c41de0e9058c041e20ef076f803bc1d40e606702b80ddde0cf05781bffc1de0af037ff83bc19e06fff077833c15ffe0ef07382bffc1de0eb057f883bc15e06ff1077833c0dfe20ef06782bffc1e20ef037ff83c41de0af,0xd580d010caa0c540bfd0bce0b9f0b6f0b3f0b0f0adf0aaf0a800a510a2209f309c4099509660937090808d908a90879084a081b07ec07bd07670738070906da06ab067c064d061e05ef05c005910562050b04b5045e040703d703a803780348031902e902ba028b025b020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3960cae5812b92048e3831b8e046e283138a044e0830382040df82fb7e03ede82f372038db82db6e036da82d36a034d982cb5e0aed780bb5a0acd680b3560aad580ab520a8d480a34e0a6d3809b4a0a4d2809332018cb825b2e016ca82532a0148003fc1fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e207003781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03501a60d2066032c1948083f81f80f807803001010107f03f01f00e00600202020fe07c03c01c00c00404041f80f807803801800808083f41c20818083f41c20c18083f41e20c18083f41e20e18083f41f20e18083fc1fa0c18083fc1fa0e18083fc1fa0f18083fc1fa0f98003fc1f40f6077037817d0007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f4041fe0f7077c001fa0fa07a03b01b80bc,0x185e18481832181c180617f017da17c417ae17981782176c17561740172a171416fe16e816d216bc16a61690167a1664164e16381622160c15f615e015ca15b4159e15881572155c1364116c0f740d7c0b84098c0794059c054504ee04970440041003e003b003800350032002f002c00290023901e2018b013400dd008700570000)) else (if page < 13 then (0xe0030002f580ac00bd40458153500a800bce027002f3009800bc004581030008000bb601b002ed006800bae017002eb005800ba8014002e4c117fe0fd07881fc0fa071fd07883840fa071030fe83c41be07d038817fec1e20cb03d81c4097fe0d306581fc0a604bd306682dc0a604d01be9832c16e05302580df4c1960b3029812c067920af056812405e02df107082ac0e2061015f882b415607101680affc1e20a903f81c4053f20f105481e40e2029f107082a40e2061014f882f415207101e80a74c1960a7029812c04f008203fe0feff81fbfa0fcfe81f3f60fafd81ebf20f8fb83dbee076fa83d3ea074f883c3e2070f783bbde06ef683b3da06cf483a3d2068f08383c2060ef837bbe05eee8173b20d8eb815baa0d4ea8153a60d2e9814b9e0cee7813b9a0cc,0x94c092a090808e608c408a20880085e083c081a07f807d607b40792077d073406eb06a20659061005c7057e053504ec04a3045a041103c8037f033602ed02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 14 then (0x33815c04e0176602b809802eae02180bb0015c0400175b02b806c02eb405700d005dfc0ac03f00b3f015807c0167802b00e002ce00560180059ac0ac02b00b3501580540166702b009c02ccc0560130059580430166002b008002cb605600d8059680ac01a00b2b815802e0167f02a00fc028fc05401f0051e00a803800a3801500600146b02a00ac028d405401500519c0a802700a33015004c0146002a0080028b605400d8051680a801a00a2b815002e0145602a0058028fe03f008ff00f8023f0038008f800c0023d602b008f500a8023ce027008f00080023b601b008ed0068023ae017008eb0058023a8014008ff80fc013fc03e004fc00e0013e00498183800c0013d602b004f500a8013ce027004f00126040c0020004ed806c013b401a004eb805c013ac016004ea0050013fe03f002ff00f800bf0038002f80116060,0xa0609d709a809860957092808f908ca089b086c083d080e07df07b00781075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041e03fc03da03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x3c01c00700307f03580fc056f006b01c00adc00d6030015bf81a807e02a7e03500f8054f006a01c00a9c00d40300153581a805602a7f03380fc04efc06701f009de00ce038013b8019c0600276b03380ac04ed4067015009dfc0cc03f0133f019807c0267803300e004ce00660180099ac0cc02b01335019805402667033009c04cfe03f010ff00f8043f0038010f800c0043d602b010f500a8043ce027010ff818007e0207803000e0040e00600180081ac0c002b01035018005402067030009c040cc0600130081800430207f02d80fc036fc05b01f006de00b603800db8016c06001b6b02d80ac036d405b015006d9c0b602700db3016c04c01b5b010c06d800b602000dbf816807e01a7e02d00f8034f005a01c0069c00b403000d35816805601a6a02d00a8034ce05a0138069980b402600d2d0086034c005a01000696c0b401b00d3f815c07e0177e02b80f802ef005701c005dc00ae03000bb5815c0560176a02b80a802e,0xb3e0b0f0ae00ab10a820a530a2409f509c6099709680939090a08db08ac087d084e081f07f007c1079207630734071206f006ce06ac068a06680646061705e805b9058a055b052c04fd04db04ac047d044e041f03f003c1039203630341031202e302b402850256022701f801c9019a01780149011a00eb00bc008d005e002f0000)))) else (if page < 18 then (if page < 16 then (0x14c0279804ee013d1028d880c684043440634404388086880271004c2009c401b0803740134401f8803e1007f8027c01b1e00f9e02f007cf00f803ef00f803e7803c00f7803c00f1a00d9a02d006cd00e80366803400b6803400b2c017e00bd005d2009002d2009003c7013801e3805c00f3805c00f3803c00f1c0120079c012007b802400f1404a00594012005a802400b0e00785002c3003c60079801ec00f0c00b180166005b002f02377dfa2f3da62c9ff03f00fc07cfe07801f80e1f80f003e01c3f81c007e0307e03800f8060,0x679066506520640062b0616060105ed05d905c605b2059f058c0579056605550541052e051b050a04f904e404c304a2048204610441042c040b03ea03c903a903950384037303530333031202f102d102b10290027002510230021001f101dc01c701b301a0018e017d0169015601440133011b010300eb00bc008d005e002f0000) else (if page < 17 then (0x1260858b042c38217d81cc067dc0e6033ee073029fb03b81cfa81cc067ec0ea073d604b015fb035812fd81bc0d7ec0da06bee067013ef033811fb81bc0cfd40ca025ea06d032f981cfac0d7ce067e5032fb02d812ef816c097740b604be2061028f102881370814409bc40a204fc2051027d102781369810e5810e3810fd80ec057ec076033f603f01dfa03b019fe03d01df102080c7880c405304062029e2031016c101880b7101680a7880c405f0406202fc405e02994047840820218202100ce101080760808403b0404201ffc03e00ff805c01f7403a00df403a00df403a015db02ddd80ee7c03f3a01db601d,0x771075c07470732071106f006cf06ae068d066c064b062a060905e805c705a6058505640543052e0519050404ef04ce04ad048c046b044a0429040803e703c603b2039e038a036903480327030702e702c602a50284026302420222020101e001c001ad018c016b014a0129010800e800c900a8008800680053003e002900140000) else (0x14209f04cef827c11fbe09f04bdf827c12fba0bd04ede827412b3a095046ed02e813c09c049022b6c177b608bbb045ed824eec127b609fbb04fcf822f6c13b7609d9d045cf82774c1276609397049ca824f401600a00470230111a20b1d1050d882874411b6208da1046e8823ec411f4208f8f046e782bc11f9e09f047d7827c11f9e08f043d7823c10f9a0ad046d6827411b9a08d042d6823410b3a08d042e5822eac1171a08bc904c82271c14e087c704b821e9c12e087c7047821e9c11e08797047821f1414a085c504a82169412a085c504682165411a085a3043c9821e2c10f46085,0x72106ff06dd06bb069906770655063305ea05d505c005ab05960581056c05570542052d0518050304ee04d904c404af049a0451043c0427041203fd03e803d303be03a90394037f035d033b031902f702d502b30291026f024d022b0216020101ec01ca01a8018601640142012000fe00dc00ba009800760054003f002a00150000))) else (if page < 19 then (0x8b816807401e00e0048015e20c905c02c01520a30444b815c07f02780f806002f013003b6016e0a004c8250110018f106482a414c0a404400a2500a803400e006002f014801f6016e0a9050026412c018b005301c00cc04001bc0d806102e014009e04d0220083a01820b00548298148099b803c010007f03881a009e0309401a007003701a80c005e02d0148023f41600ad055029011802cf707982cfec1ee0f3f5079834fac1960abef07582afbc1d60cbfb07783afec1da0ebe9073829fa41ce0c7f7074839fbc1d20e7e90728297a41ca0c5ed0748397cc1d7d60e7f3072f583976c1a60cbfb06f836f7c1b60cbdf06d834fec1ba0dbdd06d832f741b60d3df06e836fc41a20c9e106883274419a0c9d10678327ec1760abfb05d82ceec1660abbd05d82afc41820b1f105882a7041620a9f105882b7041620adb105682a7c41620afc105882bec415e0a9b105782b6cc147560a3a7051d2828f84142099c105082668413a099,0xb440aed0a970a2609d0097a091608c0080e07b8075406d60680065e063c061a05f805d605b405920570054e052c050a04e804c604a40482046d04580443042e040c03ea03c803a6038403620340031e02fc02da02b80296027402520230020e01ec01ca01a8018601640142012000fe00dc00ba00a50090007b0066004400220000) else (if page < 20 then (0x780218108070ce043021009dc00860420183fc1b00d7069031812c056f007683a81c80cc0567402e009002fe83341780b00568290059ce0c905c02c015208804380a3c01c008003881b00d006102f01700a003001067832414c096044021c00de00cc04001c40dc06c02e014009a0440180032800c004001fc08203801b80c0041a808604201533010c0840265c01e008003881a00a004f01800bed010c08401a7f83c417c0b0057829811c02ebf03f81c008003b01c40c005702780fbf01800b401e8077f41f00f407803b01c00dc06002f010007cff07b02e016e0af053025806d920c7043815809d9a0c905802b414008e044600218108040fe05f82d807e02fac0430210059fe0da06082fc1380920457402e016a0ad0548220051f60df05f827012408afe07703801ac0d0067831817e08e02f013a5c0fe07883bc15c03e0178098013fe0c105e02e01600a00206a032417009904b02200f20590200063401600a004582228209c02e00f004001d00a0032980cc05401b00b805002200a0019fc0ce04001fc0ec07102f014009e04601f003a3c10e04e01745c0e406a0330190084022e1064826412c0940440063f81e008003f81d80e206e03401780a003e0187f033810007f03b01b80bc050027811807c00eff07703041600af053023805dc00d403c81800b2057a083c010007103601a00a0030b1054810005dfe0fd07d83981c8087d506482e016a09904b0220031e00e004081e4083720a904c80d8069780ba03e01e808003e01e40ec0720340190070034a804302100516c08604200db841920b804c8258110018b60510218108036fe05b02000fe076037017807c03801b809802d4105182000f2059f1064828c051f40be05e02ec1640aaff07883b01d00d005801c3f41e20ee0740340160070f2075035019808403501100480140060024a015006801c00d4060029002ff83d81b60d806b835412c056,0x15ef15c015911562150c14c31497144113de134712f1125a11e911ba118b111a10eb1088100a0fce0f440ee10ea50e4f0e200de40db50d5f0d090cc00c360bc50b6f0af20ab60a5209e1094a091b08c4086e07d7074006dd06940630060105b80555051904dd0438040903da0384034802b10274024501fc01a6015000c700630000) else (0x9402a00e204901c00a4049d00b805b82bc1520880144a015006801c00d405a0290047e03b01800b405802b414809c04600f00590007f83c41d00d005781c3fc1fa0da06082e01600a004e0248114040fd81fc0fbd80dc066832818804ce605b02a014e0a204300dc0537007802000e206c0340140083b40af05682ac13c09c049022a800c003e810407c03801800825c0ae03f81c406e02f013003a5c0ae038813c07c02f0137702f81780b005782b41540a401700b3b81bc0cf065031809de807c03a81c80d406603201500840340117802a010007103601a00a003801800a4048008e806c032418c0c40245041f808003e81d00d805c01e6d030417e0af04e02481157003f81f40e206e034014009a030d006082bc13e08c04464831815e0a604b021c00dd80ea05e02e81600ae056829014408c04500bf25188417403ae805802a4148088017809c00fd80bb05802b414808c01666832414809404402178013209504281e40ea060b803c010007103581a00a0030b803c00fe07103601a00a0030f906b82e0140099044006002ff80f007203301780b0056829011806c0166c03541700a004c822010a018dc06082b414009d04a0072d010807402200f007002400a0030013901a80cc06402d010807402200f007002400aff07e83c41dc0d005802b40e140060020008203e01e00e3f41820a204302100f205900cd4829414408604200d404bc80b4056029410c084ff07883b01d00d005801e40d2029a3810804401200500180094e06701c40bc050027811805fe00ae04001c40d805002780f806002f0137e83681820bd04f02481152805401a006e03501800b40520268003841bc0d006482801320608003f41e20d005681e40d2029fd06e81840bbae0c905b82a414009900c5f01f808003e81d00b804d02080b6800c005182000c203c01c00a6580ac03600d406002d0150032000f906082f81600990207d03781b80db069032a520ae03700f806002f013003a52050018008001c00c0046d030417e0b704e0248115680a803a01a007803801a80c005202400a00235810c08402b57021810802e,0x183017d91783171f1695163e15b41591154814e51481141e13ba135612ff1282123911af111810cf106b10150fa40f5b0f050e6e0e3c0dd90d830d3a0ce40c800c1c0bb90b2f0acc0a7609fa0964090108aa084707f107a8073806e1067d05f3059d052c04c80464043503df036e030a02a6024f020601a2014b00f5005e002f0000)))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then (0x5922b482480255a01140840050012b4022810c00a00374107903c00e4070e060ea07303900d406603274038a83a81cc06a03371637683900c9930c420ba05b00e806d930c460b601b5e62e882a0051740b4a0a204f008803d7a0b7e0a20115e62de8288045740b4e0a20115bc2d3827803d6f0b2609c00e5a62be8270039930c460ba01d64830f82e8075890bf60b401a6ec36183680b5b1c1b405ad3e0d402a69f067013b811bb41c0060dde0e003076b07f01fbb583f00f9c50ddbbb8d8fbb0d8bb18d3fb10d3bb08d37a78cefa70ceba68ce7930c4b928c47888bf7880bf3878bef7e0ba37d8b9f690afb5a010c08400300135016809c04a82100aa0359603f41820bd05601b006002d012003282050018008001c00c0047f83d81700b7053025807e036e106b82f816e0a004f823803d4006002000fe04101c00bc041ec07e03b81c80d406603201580840360117883241700a905300a2000ff07e83d01d80bb05681f2580ac036013408203501800b4049bb8cea0da02d5001d80c005802b414808c040010407003501800b004140060020008203801a80b4041c80b4054029414408401a80a69c0ce03701b40bc050027813408c045fc06002000fa07903601700820350180083f41e80b805a82b415209401a7302b81500a7051021805e029,0xf130ee10ea20e630e240dcb0d7f0d4d0d010ccf0c9d0c510c1f0bed0bbb0b890b570b250af30ac10a8f0a5d0a380a1309ee09bc09970972094d0935091d090508ed08d508bd08a5088d0875085d0845082d081507fd07e507cd07b50776072006a2064b05e8058505210497044e03ea037903470295023101ce015000c600630000) else (0x5c01e008003f81c40d0050017eb831814c09f044021c00dfa0f406d83601ae0d50620153f41e80d806a831013a08502a5c410804401a80a402800c00400166c0b603f81d807003701780a402db00d706783241880880247e830417c0b80580280081fc0f607003601ae0ce063027812c07f02b013f8011a08503881b40c1b00b805b82801320880438063f01e00e406602f01600ad05201b009a00dd806b830416e09904400632418c0af054825810fb00d5066832418c0880246b83241820b704c82200312e057021810807102780f804dfa0ec05a82c015a0a904600b3b01600ad052023008203d01a80b3f41c20dd05d027812408aa603300d805c028013408802dfe04302100fd4e084014009ea414e084013cc825c108017f107481a7f41da06dac81c80d406603201080454b03901a80cc064021008a8a07203501980c80420114ac0e406a03301900840229281c80d406603201080454006002d010007402100f00700300120055ec084022009002800c004bb8108044012005001800975021008802400a0030012be042011004801400600252c084022009002800c004998108044012005001800925021008802400a00300122e042011004801400600250413c05e01f008003e0160074a413805c01e008003a014006420140088030012008002800e006002000b7102800c004000e00600225e050018008001c00c0045c410c046013005801c008003cd410c046013005801c008003cb410c046013005801c008003cbc10c046013005801c008003ca410c046013005801c008003cdc10c046013005801c008003d3410c046013005801c008003de410c046013005801c008003df410c046013005801c008003d0410c046013005801c008003dc41080440120050018008002cd41080440120050018008002cb41080440120050018008002ca41080440120050018008002d841080440120050018008002de41080440120050018008002dfc1080440120050018008002d7c049022802400a,0x16ef168b163515d2156f14fe148d143713e1134a1301129e121411be1175111f10c9106510020f920f3c0ed80ea90e7a0e4b0e1c0dfa0dd80d810d2a0cd30c7c0c250b9b0b440aed0a960a3f09e80991093a08e3087f081b0791073a06e3067f061b05b7055304ef048b042703c3035f02fb0297023301cf016b010700a3003f0000)) else (if page < 24 then (0xfd07d03d01d80dc05d82d40f9d80dc068033419208502653019807102e014009a044016eb83541a60ba04f027012408aec05e02ec1600af0568230059aa0c905682a4128088042ca015a0a504281a007003001480231015a0a904a0230110085d006482c015a0a00470216d815007f03b01a007003701780a402c008ae05401fc0dc06801c00dc06002f0148038011780b0056829011807d0368136fc0fe06f82000fe07602780dc05f4e06701fc0bc050027811805ff80ce06601c40da04eec05e02c015a08b0164001fa0da06082f81600a004f0248114040d006683241600a00470216fc0fe04001fc0ec05e02780dc05f7007801fc0f2071034013c0614e06701fc0a004f025011801d9c0ac03f81c40de02cbc03e010007f03e81e40d003701adc01e008003e81c40d0050016de01f00b904001e40ec06802a80d7041720ae01a00b8031ae0c903901a80cc06402b012008e042011001be01e00e9072032418c0af04b021c0d1f407c03d81c80d4066032016808403a0117f03c01cc0ce05f02c015e0a604701fc0e202efc06a02a00f20750147f03e01cc0de06c035c18c0b604b01d80ad7807c02e40fe07d03c81d80d0035bc03e017208003e81e40ec06801ae802c0140095047022010bf80f007203301780b005682a410a06c0166702fc14e08f045021b841ba0d403e81740a97807c02000fe07903a01a006e035d806a83041520a004c822010a018bcc5a7051027804401ebc03e010007903b01d00d0019bc03e010007d03c81d80d0035014ff03e01ee0f207302d80fe037e506c03401920a904402140914c06e83300fa06c028013408802dbe03f01ba08003e81d00e204d01e6702fc15c08f045021801df00f007203601a00c906202a01100680245f01f808003e81d00e205c01e00b7601ae0d506783241100850246c030416a0a004c822010a0189402a00d003801b80c0052007b604c825410a03601a53019805c028011008600ca3035c19206602b012008e0420037b02f81760b7055829812c036fe07803bc1d40e606701fc0e3ae0c905c028013208804380635c1920af054826410fae0c905b829811c088043fe838019a0bc05802900c002cba05b02d01660a204900dc06bd60d006783181600af053023809c02e,0x19d0196d191718b3185017ed1797172616d0167a15f0155914f61485142113d8138f130412ae123d11d91175112c10bb10570fe60f9d0f060e890dff0d680d1f0c950c240bb30b5d0ad30a8a0a4109d00960091408b0083f07dc077907080697064105b7054604e30480041c03d3037c030b02a8024501e20199014300e0007d0000) else (if page < 25 then (0xc505a02a014a0a201a80a75c1aa0a004c825011008700c4001e20eb06802c015e0ad03874035c1a00c906202200910007883b01600af055823c0e1ec0f306f036c1b00d704b015bfc1fa0fa07b03c41dc0de03f7e83c41820b8056828008179060020008203e01e00e3541920ad05482641100859b02d80fe07902080e006e02600b4a016e0af05381a007003001480225208402200d4052014006002000b6c08603b011807c03801b809802c00e004001fe81ec0f407983481657e07f02000fe076037016c07d4e08401b809e000ff07883a01a00b0037813c05ffa0e106d83601ae0c10307b03901a80cc064025810807402200f007002400ab803c00fe079038813c060029b260e00428180045c00d402e813403bcc0df063825c11e08502370833c1600990470230111fa0f407403941880ad0520193c41920b80548290110028f907883601920c404401235016807d03c81d7b81b60d0067831811c04eec06d834019a0c40460132500a803400d40600290130022000da06082f015e0a004e0248114040b803c010007f03881b009e030ad008a0148028013e00ae05401fc0f207102800dc05e029bf03f810007f03d01b80ae03e9402a00d003501800a4032005a603300d805c0280134088021f005b02000fe07603881a00a003801b80bc052016fd07c83041700ad0500103841ba0d403e8176500a803400dc06002900c801fa01ca0d8064831814a048e807383601ae0d00648220091ae0c905b82bc110087b2409204500480140060025e02d01600ad05502a014409504600d4058029e905a02b01500a50510092580ac03881340780300168093a416c0a8053828810c037014fe03741b40d406602700aa04d9483c010007f03881a009e030fc07c03901a80bc05c02d414809403e81540692906701fc0bc050027811805ffa0da06082f416e09904b82481150006d03041780b705002701320920450103541920b1052026410bb00b7054828013208700c6a8324148099046022010b0107e83d41d80b0056829011802cfe077030016c0b0057829813c08e03f80dc05dc20df06c035c1a00c9062026412808802400625812a05501b00d403c01d00c005c02d012008801800a,0x192c18d61873180f17b9175516f2168f163915e2158c151b14aa143913a2135912f512c6125511ff115c10f810b9107d10270fd10f6e0f180ec20e860e300dda0d760cf80c940c550bd80b740b100aac0a0809b20976091208bc0859081007b7072006ca0666060305a0053c04a5044103d1034602fd02a7025101e0014900b20000) else (0x25206102800c005a01d0070023601ae0d306803241880970440122fa0ac03e81340780300168092500a803c81a006e02f0148022fa0cc03601700a004d0220033a01ae0cf0648264091620ad043021005d600a303c81c40d3fa0b00518230059fa0b0055029011808604200b2000e106f035c1a00990306783241820af05002301112e057021810806e02780f806e030014fc03601700920450218108071034f602c015408c043021008203d0165801c008003f81840b804f0104b815c03b01b80c005e02d013003ab81580a8018fe83c01800a8018f80324180041018fe03e01e00e106e03601ae0d00600280100060fc076832418a08504001f40e805501e00c7f01da0cc04001f40e805c028013408803c0067402c015e0a90520220050027fc07c03c01c20dc06c03401800a004001828013406002d010007703a010407803801b80d4029fe0fa07983b81bc0d705f01fbfc1fa0f6077037817c07e8003fc1f40f606f02bc0fdfa0dc056828013a0990460217f41760b005782b414808c0166d02e8142099049022bfc1600af055029811c02ea0030010004101d80e006e035c005b829c10e040018ff83c416e0b0057829811c02ebb05c02d41560a404a00d35018a0540228016de15f413c09c03080872615f41b60a202080f405a02200f4001fa0f4076037017607cce064831410c05402766832418a08602a7602f016a0b005682140595a01ae0cf06302dc15208a044002800de20cf05f02bc14c02efd07883b81a00b003c81a4053dc0d0067831811c07f030817ff41e20ee06482a40e12807883a419203801800a404c008f106c03241880a904401238183c00e1a20c4052025010bac0b604b824811e016e2e0f003901c00d4066ce05701b80bc050027811807c030017809a5c0ae03580f806002f013003a680b403a00f0070024011f0832417009904b0250111ba0d405a025412408400a50018007f038810407003701800828204f02480c005e0200060022800c003c818408203e01c00c3fc1fa0fb04f027012408a,0x174e16ea167a161615b2154e150514c9148d145113ee1397134112c3125311e3117f110e10df10a310670fd00f460eaf0e4c0dc20d1d0cba0c640c0d0baa0b470afe0aa80a4409fb09980942090608ba084707f007a7076b07150695064c05e90586053d04cc04760451041503cc038002f60292023b01e5018f011e00ba00560000)))) else (if page < 28 then (if page < 27 then (0x17007802000e206e03601a29c0ce03701780a004f00b801ee00f004001c40dc05002680c005b2805401a0082037014801ffc1e20e106b82640c1c20d705b82a4132018fd070836019a0c10304001fe0c105c02bc14004086042002ffc1fa0c105802bc15a0a00206ee2be836814409e04e024811405a01100780380120055ce2d2fa41e3ed07ef883601920c60548220091fc0c105f82d80fc03f8003841ae0cf06482800c12805401e40d003501800a400be20eb05e02c015e0ad05200b3b51c0fdc1ce0d5064831812c0880438123f41aa0ad050027410bfa0d806a834818809402a7f83f41820bc05802bc140040d706a82e014009904a022010f3605b01fc0ec03b01c00dc06a016f807801f40f207603881a00a003501680a7d81bc0d8064830013208702b0102e00fd07683341000710340140061800400030013380dc05e028013c08c0300100038018008c00548294080035012fe83c41d80e807082c00e1fe0eb05f02c015e0ad04700bb84146059a30300166820b603b00f807003701780a402d4006002000fa04101f00dc06b6c0a803f81e40d003801b80bc0520160046f828ff41e00ed07503901980bdfd06d02f415a09e049022bf81800b0051823810007603701780700300107f030010007f03b01b80bc04101f00e0060020b0038010007f03e818409e04d0106b83241520a004c821810803600c4001fa0fa076037013a09503e6c035416a0a90500264031fa0bd05180f7f41e20e106c02740c1f20d8068032418c0a90245001800a304000e006e0350180082800f1060028c10003801a80c00411805d02580e805801e00e004801a00a0027f83d81ae0a304c80fc06d460409401a007003501680a404c0089a02d00fa07401c00d405a02900a4a015003801a80b40520260046601b00b8050026811006002000700300115005002680e006a03001680a404c0200070022580ac03e81b006a02d0148032e20fc06e82000fa07403881340797105401a006e03501800b4052026,0x16e5168e162a15b91562151914d014871430140e13ab12f712df12c912b3125d121411bd115910f610de106e10250fcf0f6c0f090e980e0e0d9e0d2d0cfe0c740c2b0bd50b720b500b2e0abd0a5909cf09ba0964090e087707e0076f06ff069b0645061605cd057705060495040b03b503a0033c02cb026701dd014600e200710000) else (0x15a41a809202a7f837c1ae0d402a013b0817409a04201d008803c01c009002800c004ba05b02d016608701b80d70010004f02481040700370178080018008fd07903c41da0e60517403601aa0d3068032418c0950447f83c41ae0d0067821c09dfe0ee06b834019e0870277f83cc1ae0d5063026412c056ddc57d051016808403a0110078039d00b805802bc15a0a90510248114028d706a832415e0ad05482881320920457403601ae0d506482881420920450123fc1e40f107783901450007e83c41d80e406e03401780b005101f00e1fe0f7075039016e0a2ddc62302d0108075fe0fd07d83981c80a2ff07d83981c80db0516ee0510278138092045021809e042011004801e00ada067033019608a0278137f81f00f006081a00c00500240103f81f00f006081a00c00560280120081bb8b260a2021008bf81f00f005801a00c005002401033b19340859d0c96042ce46490217402e01600a905302901440920457e83ec1cc0e4065828813c09c049022ba81b40cc0658228095d40da067032c11404af206d03581a60920297903681a80d3049014bc81d40e6072028a8812408a0430213a81b40ce066032c115cc0d6067031c10c046d706a830417009904b022010bae0d505c02801320960440217a01ae0d5068033c1920a2049022810b2805401a007002f014801f3012408a043013000dd00e006b83541a00a20438180091d00d606a834011008702b0138091580a803601a007803801680a404800c0045e40a004d01680a404000e0047403801ae0d0066828810a0600247b03b81d00e7063029a500b5052821407002d0148098011d00d706a83401920880428123c41d00d506482641100850247403541a00c904c822010a048d006082c0144099049023811808ad506682d41520a20450216d382a014405a01d00a004401ebe03f010007d03d01d00b802dee06b834019e0ca047013abe022e8812608a02d00e803c01ca0030008203e01c00d405a020a703380c205b028013c09a0460075c010007103701b00d0021,0x1745171316ca163415de1554150b149b144513ef138c1319129c121f11a2115910c1107810390ff00fa70f000eaa0e3a0dbd0d7e0d0e0ce90cc40c9f0c2f0bb20b690b200ad70a8e0a520a1609cd0984092108be084107ea07a1073106c1063705d30563051a04a9044603e30380031002ba025401f0019a0182012c00c800570000)) else (if page < 29 then (0x10007f83f41e20cf05801c00dbfa0f106082d4132040ff05f821810804101fc30210027ec0de06c035c126056ec06e035419a0c904601337715f414405a021010407e03a01b80880394102800c004000b0044a01ac0ac05401a00ac03801a8022b00e406a03301900580060027e83d41d40e606a828bf41aa0cd05e028013a099b803c0100071034014009e02ff005602000e206c034014007802d0120033fc1fa0c1054826410e08402000d4050018002cb015807102680f006a02d014ff021c10807e0025c01fe0d7068033c10e08003881a00a004e0187f83f41d80d506082c015a09904381f0081e00a804001c40d005002680e006a02d01480237715a41440920210088025ae0c9050026412808700c7802000e2068028013c06002f0100030011f00d806002d01500a004c825011003800c77035c1a00ca047021810804efd06a830414009d04c8232000ff07e83b01aa0bc050027813208c04381f3501580a803601a00a804d02080e006a008d005c02c01440a004c822010c08400c7482d815c0a80538288108028e405a02a014a0a204200d400bd00c105c02d81680b005702b01520a204402181080289a02d00f207301e00e006e0350127f83f41f60f10748324145b00a004c824c110018fd06a82f015a0a004e82679816c0ae054029c14408401457d054028813805a01d00a004401e00e7f83f41ae0d506502f81740a004c821c031c80bf05c02d01600ac054828814009c04c821c108035014006000bd40ce066032c11404f026ff835c1a20be04f821f3017a0ac04682281097906601b00b8050026811005bd80b0056829011602cfd07883001500a304001a00c203801a80c00520208003fc1f40ee06b82f80fdfa0f1076830010c0840400134070035014808300100050026810407003501800b404000e0047e83b01a00cd0620274099f00f707903981ac0b603cea83401700b005002641180880438062000fd07d03d01aa0cc056023411408403e0033fc1fa0fa07883901aa0cd05802880f8070ff07e835c1aa0ca05d028013c09904380633010e04c0025001800b605702b010004101c00d4060020c005602000d804101c00d405a020002ff83781ae0c905b826410e056c005402000d004101c00d405a0290100023f81be07e030817e680b402080ec07003701a8090029fa0f306e03601ae0d504a0152b4833012404c,0x1b151ab11a681a1f19fd19b4195e18d11887181617b3176a171416b01626158f152b14ef145713cd133612dd128711fd1173111010ba10220f980f1b0eb80e550da40d330cdd0c940c3e0bdb0b5b0ad109f909a3095a091108ad086407c0076906d2063b05e5058f0512047a03f00366033702ac022f01cc01420106009500320000) else (if page < 30 then (0x19c05a027010807401e00e004800c004c9859305d028813c09c0117f02100fc004f004201c0009fa0f107703b01c20b00387e83c41920af05582a414808803800a3b01780ad054821405934066831016808804281d00aa03c01c00d406402dddc57d05101840be04f02100e804401ce805a82c015209904280a3a41ae0a905282801320940440062500f1076035017808503401500700300160023d01b80d5064826410a054ff07e83e81e20ee076835c19e0a203f6d03401740b004c82381180858003fc1f40ee06b81f808203f01be002000a004d02080e006a02d0100038011800ae03c81b80c204101f00e006002f013003bb01b80cd0648214099e40ea06a033019008403501100480140060027e83b01820ad0520214059fa0d50608274132085b803fc1e00ef04001c40d005002700c3fc1ae0c104f826411d50085014001b700f807203501980c805d02d0150098042011007311836818005a0210102e20ce037014009e04a023003a000ff07e83b81d40e406b82bc13c09c04281fa000ff07d03b81ae0b704e02140fdf40f607a03cc1a40bb05b81cbfc1b40bf05b827010b700ad05482981100850147f83f41ae0cf05b82bc0fd2807e83c01800a80340100070037003cd816c07603780e006e02f015809802d7007e83b419a0c004001c40d00500204001fe0fd07703b01ae0d0066831015e09e04281f8099fa0ec06a834018008502601029e08003881b80d806802800c3541920b7050026410a0188003fc1fa0f607303901bc0be05101fb5c1aa0a004c825810a018fd079835c1aa0c404c82500a9ae0d5050027c13208500c5702b00e2031ce03901a80cc064027010800c0049483c010007103701a00a0030f004281c000dfe0ef06782b8100071034014007c02f013003bc015c08003881a00a004f01f00bc04d0007f83f41dc0d706082f817a09e04281fae016c0a004f026412808804280dc030007d705c028013209404400625205002680c005a0200070022a00a004d01c00d405a029013008001c0088003f41e80ec06a833417807c8003fc1fa0f6077037818209c04281fa580ac036013407803501680a7fc1fa0f707883b41ae0a2d8050026412c08d0440214031a808502a001b3817e0ae04782165c10007f83c41d80d005802b80e003e01800bc04c00e,0x1a5519d8197f1950192118cb184e1805176016e0168a161a1582152c14af144c13db135112ba127111db1185113c10be107510460fa20f560ef20e5a0de90d860d3d0ce70c910c130b950b170a650a02099e094808ca0874081107bb078c071c06b8068905f2057504ea0460040a03a6031c02b8023a01d60180011d00ee00b20000) else (0x3681740a204f0270114086042010804400a0030013fc1fa0f106683241820bc050021c0f8040e9064829814009f04c825011008700c6b02d815c056014809e520d506803241700a004c821c10804801a809003000c0040016e815c0a204f027012408a04200b8009ae0d006483101320870247302d815c0a805382881080298003f41e20ec07203401980b0056028811a08a04201f00e000ce806a83341920990247f83f41e20e806802b40e10007f83f81fa0fc07d83e81f00f707b03d01e00ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06b83581aa0d406983481980cb06501bdd00d7068032413208702450018008002080f0070009e807302c015c0a9052022010a028003fe83b01aa0cd06482300992807002a00d006002080e006a0059403f41e20c105b02a014808f04381a007003501480237715f414404f026812c08403a0110078039fe0fd070026410806002000d4050018002f702ec1600af053023805d2907802000e2068028013c05ffa0e106a8324182060ff07803bc19c08003881a00bc050027811806000ee106a82e013208500c7f83f41c20d7060826412408a0300103f41c20da05d02b414009e04c824811808a042fe82c015a0a404601b408203d01a80b2e20c005402000ea06802080e006a0300148080011fe0fd077035c19e0be05b81fbb01c00a9042818008203d01aeb82d41520a004c8250110018b803fc1e00ef06781c40d806802800c2e00ff07803bc1000710340140061800840200013c015808003881b00d005002080d405a0240067f83f41f40ec06d035418209e04902280f9fe0f0070035c1a00c906002b81520960440210100068030014009c04101f00e3c01c00c6054825811c08804202000d0060028013c082037f005702000e2068028013c082037017809bf41c20d005402640c005402000a2000ff070835c1a00990307f83f41c00b005782b41320600207e83b01c00d506802140c004c9603c4152071026810406a02d014f882c405c02cff07e83c41dc0d005681c25010007e834019c0c105b02c015c0a8050026410a06802000e006a0290044001a00ce06082f01600ae0510280132092046022810a0408003fc1f40f6070833815c08f04281fb7715f414405a021010407e02f01100725c0ae037010406e02f007001e000fd07083541a00990307e83c41c20d504c8182980fd07083740d6050026811001950084014001350108054002700288108060002780300100071034014009a04101c00d405a020fd07603a01ca0d50548216000ff07d03d817c09f04781fb3810007103581a00a004f026811806000eff06b828013e08701fff83ec1de0a004f826411c087,0x1ebe1e1a1d901d131cca1bfe1b811b2b1ac819fc19b3195d1765170f16b8163b15e5157414c2143513ab135512f112a8120411bb113e10a7102a0f850f220ebf0e5c0dde0d6d0d3e0ca70c1d0b1e0a6009d60966090f089f083c07cb079c07460653059405160496043203db0392032102f202c3028701f0019a013600ac00630000))))) else (if page < 36 then (if page < 33 then (if page < 32 then (0xf005702000e206c028013c08203701800bc04d2c07002b00e206002680f0060024e806a83401920b8050026410e04800c4b82000ff07883b01c00d005801c00c004101b80a65208402a813406a0240040017fc1fa0e005802640c004001880a6580fd05602040fa03501680a40192e07f83f41e20e0068030415a0990380180080030014dc02580ff07e83c01c00d5068832418209904381f00d0060028010006a029002f383601a00c9054822010e048e506c03541a00c90548220091e00cc04001c40d605002781340880300065c419806c02801340940440064d016807902a81040700350168016b40218108029004f083241820a904c824811008604201873018a0c0022810000dfa0e106e8324132096044021006a018fd070837416809504200d75016809c04a821006b2c05601f409a03501800b40494107802000e2050027813406002f016c001fa0fa07603700f207501af402c015209904b82541100870147803a01aa0d006703001580a9050026410e08404001c40bc0500240118080018c005602a010007102680e006a02801000170016808003a010407003501680a4040014e0607203501980c9c0c1c807203501980c9c0c1ce0e403901a80c90007e83e81b80bc03c81d406b0c084011ff83b81ae0cf064823809d0c084021fc03c01b00d50678324150096044021c0d0048e806c031416e0a6051026411008604200d4050018a204302100b404101e80d403db00b804c824c110018b083f41e00c005802a811808604202000dc05002080e006a020fd05802a811808604201b408203d0165c01e008003881ac0a004f01800b6e00f007782000e206c028013c061b00a204c823c11008604200630016808003c815408203501800b4040005f607983781ae0d504c82580ad16042015803c01800b804800d7007802000e206b028013c09a030e806a832411e0880438123381800ac04001c409c04d02080e006a020002d3019805c02d814009e04d0220033901a80cc06402d010808203f01d00dc04401c009002af81600af05302380e206f027e482c014008b044021810804eb882a00f206801a80c0052005b803c019c0ae05602000e206802800c0059d00d506783241100870244d01fa0c105e81d00700350120052520d706803341920a004c821c10804801a809003000c0040017d81d00d706a83241400990438158090018e906482a00f2069f005402100f20690024a01980a804381a009803801aff83f41e20c905782a40e1fe0fd07d83c41b00d5064822010e048,0x1cd81c411bd01b531aae1a4a19da196918b717b7175416f1166716031592155314d6148d141013ba1371130d128f122b11bb10bc10320fa80f690f1d0ed10e6d0e4b0df50dd30d3c0c980c350bec0b200aa30a3209c1095e08d40871080d079c074606af063e058e052b04c8046403d903830312024601bc0180013700d3007d0000) else (0x3fc1fa0d706483001320600207e83b01c00da054827810a0600167f835c17c0af050027c133fa0e906c035c1aa0d0064831015209904a023011008502a0120031fa0e906c035c1aa0c9054828013208502a0120031fa0e906c035c1aa0c905482801320880428150090018c005f82d815c0ab04f00fb7615f414404201d00880394104e01700aa03c01a808003a00cdd85a5051027408403a0116002d810004101d80e006e035013005be81e60de06e036c1ae0ca02d7f83f41ec0de05f02bc1560a703f6602d00e806c02e014009a04a01e00e006a03200a0033a01ae0cd064822010a048cc06002000e205c028013408804101c00d405a020de810406b9e0c905782b4140088042ff83f41c20d706482640c1ac0b604f025c10a007fd076036815a0a904f0214059b40ce06582ac11404aa083c010007103401740a004d018008001c008b803f41e00d405e02a410a08003401500a00300165841fa0f006a030015208504001a00a805002080e006a0300107c03c01b00d5068032415009904602140d0048fd05d82bc15a0a404600b3e01c20c906002d815009904b022010a03800c7e83d01c20d5064826410a054cf06482bc15a0a00460223a01b00d006482dc14009904281200312c07e830417a0ac038813406a02d014cb82000ff07003041780b005001b80c004001800a400f70078038019c08003881a00c0050017ec03581a00ce0648310110086024011bfc1c00d706482380e206f03000bf8010a0600037403041520a404c82200510007f83f41f40f106b833c1600a203f01c3a41680ac0540294144035014cb01ac0cc05601b00ac03c01a80c00539c0ae04f023c10bfe0fd07d83c41920b005101c2580ce06602b00d804e01e00d40532806a02d81580a80428150070035014ca015c0ac05401a007003501800a400ffe0fd064830416c0a904c822010a0400140062500d405b02a010a06802a0104053fe0f707503981c80d70514001fe0fd07b035c17c0ba04f027010a07e9402d815c0a803400e0060029003f703180fc07003781a80cc056027012008e0429403581820b605882a00d005601a80c0053fe0f306f036c1b00d704b015a980fd07683300b805002681280892906b832418e086013005801c008003ec035c18a0a004c822010a01800bc001fe0fd077035c1820af050026410a07e0206b02d813c097042815ffc1fa0c105d82c0140040ff07e83a41ce0de060827010a07ed806a03401980c90630220108048b803f41aa0cd06482301000710340140098030e906c02a414e0a004c822010e018,0x1d461ce31c731c1d1b451aa119f0199a194118d0187717fa1797172716761620157c1559150314ad1464140113b81320127b11af111810c2102b0fc80f720ef50e770dc50d470cca0c5a0c2b0bd50b4a0ae70a690a2d09ca095908db085d07c6075506ff06740603056c04e1047e040d038f031f0287023e01e80178010800700000)) else (if page < 34 then (0xa003f41c00c906002a411008504001fc0e006001c00d40500208003fc1f40ee06f02dc0fdb00d006482dc1600a904402140f207103480a3f41e20ed07403801ae0c904c82140c0054fd079835c1920a804c82140a8028ac03901a80c803701600a404e0060027e83c41da0e806b832413208502a00b3f41e20da06703241800bb050027810a0400167883841ae0c905b82a41320858083f81fa0f107783a01c00d7064830013208503f81e40d206002800e006a02c014fe83b01b40b005782b4154092047823011402cfd078830013206002a01029c0ce05b02b80fe061028011806dd00d706a03241800ac054022010a08003c81840a805001c00d7b01d60bc05d82c015a08c0167403601ae0d006482200d2047fd074035c1aa0d0064828013208502a0062fc0fe04001fc0f206e02f010406fe20d806482a014009904281e40e206902400d80315008003881b80d005002680e006a03001680a4011fa0f1070835c1920c0054826410a07f03881840a805001c6a03381800b604281fc0e206102a014008c04101c78832415009904281e40e206902a6a03381800b604281fc0e206102a014008c0380186b83241820b704c8253601920c606201e40e2069fd078037c1ae0c9050026410a07002a0063a01ae0d006482dc15209904281e40d2018d4067030016c08503f81c40c205402801180820380187f03e01e00680300140090040018ca01d80bc05802b410a06801c00c00580290044001fe0fd07903c41cc0e406802c0144070fd06b83541920c105d027813208502a7e835c1aa0d0064828013208502a01200310007f83c41d00d706483041320850380120031fa0e806b83541920a004c82140a804800c7f83f41e20d00540104063ae0d006702c015c0a004c825c118088042eee2be82880fe05f027810807402200f0073601ae0b7054826412808800c5c02800fd07803801800a904282000e206e030014008203e01c00d4061d00d806b834416e0a904c822010a028fe07e83c41780a404601f8059680a803a01a008203801a80c005a02900a0022800fd078830015a0a4046020008203801a80c0058020a003fc1800bf04001c40c204101c7f82fc08203ffd07882f015a0a404600b3fc1fa0f707883901ae0d005802880e1a80c005602a00f206803081500700350100022a010c068027811807003701800a404c016004001fa01ae0d0064822010a069022fe83cc1ae0d5064826410a054fd07603681600ad055027812408c04500b3f41e00e006a83241800a904c821410006803001400700350107802000e2068028013406002d0100038011fe0fd077035c1a60c705f01fb0016808003a010407603801b80d4049fa0df06b83541920a004c82140a8018df06c035c1a00c904b82541100850245c01fc0fd07803841b40c9054827810a08003f01c40d0050020f403841be0d7064826410a04800c4001fa0e106d83601ae0d00505c02c01520a404400dc04e007,0x218c20c020691fd21f481ed81e5b1dde1d471ce41bd71b401aea1a7919ae194b18e8185e17ed174916a515e7154314d3142f13e613901306127c11cb115b10c310380fbb0f310e990e0f0db90d2f0ca20c3f0b590adc0a7909e2093008bf0890083a07bd07260682061f05bc0532046703dd037a02fd02800203013700c700630000) else (if page < 35 then (0x7f033818007f03c81d80e205e028013c08c04101c00dc06180084040011008203e01c00d405a0140040017601a80d0066032418c0a90440210091b00d006482a414e0a004c821c090018fe04202000fe076037017808803e012005001e00c002f803381980c005b02b810808003801400820380180067f41e20c905481fc0de04fa0030016e0b005502a411c08604202000fe04101c00c0041e00ae04001c40d0050027810406e02f014fb03781ae0c904c821c0adfc0f807303781920c605b026412c07e03c815b2416c0a904c821c0ac03601774032416c09902b0138090036fe078035c1920c0054826410807e03c81a40c204101c00dfa01700a9044021810803601700a3fc1ae0cf06482bc09dfc0f0067032418e0b0057829810e08003f81d80e205e028013c06e02e0077e83c415c0a4046010407a03501700b2820fe07883801ae0ae04382000fe076037018007c03000f007001de00c004001fc0e2068028010407002f0106b83401920b9054826412c08e04381230015c079038818409e04101c00dc06002f0136002b80f206e030813c08203e01c00c005e026b805001fe0f006002c015e0a604702000e2068030814009e04101c00c35c1a00c9054826410e07903881a7c01c00d706803241800ae054825811008404001f80d006002801040700370105001800a20430210100079030816808203801b80d4060020a083c01ae0d1064828810c08404001c80e206603201740ac05002400c005e020ff07e83441720af05682a815202e0166b02fc16c097042815f241800b8050026410a0540200063c019808003881a00b8050026811005bbd01a80b7f41f00f107083741b00c00540278138099044021407002c00c001bc41b00d0064831011007903480a7f41e20da06a03381920bb050027810a0540164001fe0fd07883741a00ce06483141760a9050027811008503f00a3681760ac04f027010a02c0037f83f41c20d506802640c1fa0ec06f83681a00c90548280118088042813805c02cfd07c03841bc0d806803001400800307e83841ac0d5064826410a06002b8063f41e00e106482a413208503c81a40a802c0144a01fa0f106b0304150085034015807003701a80a400f7007803581920a0044021410007f03c81a00ac05001600a7841be0d6064826412808502b8063f41f00f106c03001780ad054028013208804280e0058018cf06483141600af050022010bfa0f807083241800a804c82140a80380140063a01b00d406803241800b7054822010a08003c81c40d2054028013408203801a80c00500200044a02000fd07003681820a8050027010a06803001000700350148067801b00c906202200c0057023801e580ff07e83801aa0c906082bc15009904281c40c004001a80a65208602300dc052016007002000f0007e83c41a00c906082c015e0ad05002140e0040d506482e01400990428062000f107603800e0060007801e800c004001fc08203b01c00d4061e20d506482a013208503c81a4053fe0fd078834015e07903480a6b010a03a01600780380068003f41e20e006482a41400850388180058029a003f41e20e006002a410a08003000e006a0300107e83c41d00d4068030016008003f01c00a804101c00d4052020,0x24e7242923922315229821e7213620e020211f971f411eaa1e471de41d261cb61c6d1b7b1afe1a25199b191e188717f0170a169a159b14dc13dc135f131612a612291206112e10be10270f4e0eeb0e950de40d670cea0c530ba10ae20a7209b4095108ba078706ae063e05720501045c040603a2033102c1025e0208017000cb0000) else (0xf107781fc0df820bf05b01fc07fec0d806b8348192096043815b541a00c906302a011007903480a6520d50680324140099047821c1080480120060018008002ca01fc0fd07883241820b4054028814008403f01e40d003701a80a6500ac054028813809204502100f206803080d4052021ee06b034018c08e03f81840bf0007e83c41da0e606e03601aa0cc056028812808d04502100f80549403f41e20e006483041500a204c82100d006001c00d4052019002fe83c41c00d5064818001a005fd078835419a0c904601300597e07f03f41e80f106a83241820b605682a013208704202040fe07c03b01c00c0040014ca01fa0f107003241820b4054028814008403801a00c003801b80d40530007e83c41aa0c905802a014009904382100f20690148063f41d80e006a83241180600265c025810007f83f41e00e006082b014007103601a00c0050027810006a0290067f03b81c00cf064829813208e04381fc0c204ed806082dc13208804380635c1920a604c823810fc00d7064822010e06001b00bbf41e00d506483040e0060bf04d01fc0b404001fc0ec05e01d80e006e0350120053341920c1056828011c088fe07d03c01980a804001fc0f807603901b00cc06402f014009e04401b80c005000ce8073835c1980c9062829c14009904382100ac04800c7e83041600a805202300e206d02680a3f41c20df067830415e0a004e021c0810007e83681820af05002781380920450103f819c08003f81d80bc050027811806e02ffe078032418e0be05802bc10e07f03880bbf81f00e606f03601ae0c905b026410e07f03c815ae00f004001c40dc06802e813408bfa0f307603701aa0bc04f027010e07cb005782a814c08e03f81c40de02efd07d83cc13c09c043dc01e00ce05702000fe07103601840a00309603501980ac03881500780300127e83841920c1054826410e08403080d7fc1fa0c105c02c015a0a00207f02fc16c0ae04e80fbf41c20c906082a41320920300103801a20c905701c40c005001f00c004c0200040017b01800b005682a0144092046021810808003400e006a02c0100012b482881240860427603141600ad05502a014408c01a80b0053e20d806803001500a2050026411008604202000a003801a8080031fc0fd078030015a0a3043021010007f03401400700350180082580ac038813408203501800b4049fa0f107683541980c9050026410e084038812003129042011005a02400a002000bb40bb0560278138087016001252084026812404801400400165208402681100480140040016520c004001fc0820380178083f41d80da05802bc15a0a404f0270118087c9062830008a0400037783a81cc0df06702b80ff4006b83241800a8044021c10007f01c00c0050020fd07d03b81d60ca05782b40d54e08701b00a404fc00d706482dc11008703000bae00f006702b80fe0790388140082030014e7832414c099043815806c018,0x2160213120f5209220221f631e8a1dd81d751c9c1bc31b601afd19e318fd183e17db16db164415ee15a5154214ec143a13e412d8122711aa112d10a210180f8e0eea0e790dfc0d8c0d430cb80c470bca0b670b1e0aae0a0a093208f30869079106c6065505b1054d04ea0486042203be033402eb029501f0018d015100ee00630000)))) else (if page < 39 then (if page < 37 then (0x6b832416e0a904c821c031fc0c004001fc0ec05e027810407002f0107f03c015c08003f01c40d004f02080dc0536106601c40b8050026811005b89417403abd20ae0176e833015808d0438033f41e20ed06a0314109fe0fd078833c1920c6054822010807f8003f41c20cf064830417a099046821ff41e20c005e02300800290128017601800a004c822010e07902000e4053e20d8068032418c08803c81a4053e80bc05a82c814809901a7e83ec1cc0e405d828bc41d20c9060029c10007f02080e005e02901000235c1a00c904c821c0aa045002fe83d01d80e607203701960bc051027813809204501f3f41f40f407603701b40b5050826412408a03e4b815c06e02880f806002f0135602a00820319b830015c08003f81b8082038017809a820a803400e00600290130023fc1bc0d706482d815c0a804c823810e056014dc41980a803601700a00440140033fc1ae0cf06482dc13208702b780360182099044021c0f207001c80a7f815c08003f81d80bc04f01f00dc06002f0135fc16c07601f00e006e02600b6002a00f2068030810406e03001780a4011800ae03c81b80c204101b80c005e0290077702f81760af056823805de00b405401e40d2034fd06683241800b504c8150081fc0f004001fc0ec07103401780a003701800bf0015008003f81a008203801800bc0520260100022f20fe054021010007903881a00bc03801b80bc0532805b82a014e08703400e00600290046d834019e0c605782380fe071037dc01fe0f006f034019e0c604702000e206802800c005fb00d0064831815208803c81c40d3fc0c004081e40e3fc0d605b01e40eff40f607a03a81cc0e406902c81457007802000e206802680b7f81e00df066030016c0b4054823810e08003c81c40d005e02080d006137078030015c080038813c08203e01c00c005e02dfd076038016a0a90460180059fe0df06782e8138087ddc57d051016808404101d0088043fa0f106803241500990300130051fe0e006002b015009904382000f206002a80d406002f01480800110007e83841a00cd06482640c10007e83381920a804c81800a2028ce06601840a3c00ce06601800a3800a803c80e406b0007e83c41a00cc06483181600a804402100f206902400a7c41b00d406803301920c60440210091e00ce06601c00a3aa0cd0648318132048ff07e83c41ce0c905802880e1fa0fa07883541820ad03e7403541a00c905802b01400990438210090018,0x1c0b1bb51b2b1aa11a3d1a1819f319aa196118e4186617f61779170916b3166a15c6156314b2141b13b71388130a12a6120f119e113b10be10270fc30f390eaf0e590e100dad0d160c720bcd0b4f0adf0a2d09bd0981094508d5087e079906f40691064805d50565048d042903b80389034d0311025201d50199015000ed00970000) else (if page < 38 then (0x2be836819c0cc05b02a014409e04e01a00bc05c0220104070036010802000f7e0a704d81fc0fd07c03c41cc0e4064830016c0b5054026410a07f03c81800a004101e80dc06802800c4d816c09703f81e4082037014801f7715f41fc0c005b02b814408003f81d80dc04202080e006e02f0130088043fa0f1064826410c08403c81a40c0018e807083401920b804c8214090018e106482e013209400c7702f815e0aa05300bba016a0a104c82140c0028fe051022810c07e0037e83c41a00c105782b414e0a00380102b815007f034013c07003701780a401c0088003fc1fa0f107603a41b80c905e02880f9fe0fd07883401820af04c821c0e0040fd07883b415809c046821ffc1fa0f107683981ae0c60628288132096042015b5c1920b5050026410e018fe07002040f2071fe07802000fe07603881a00bc05001b80be520ae038813c07c02f0136a83241820b504c8062fc0fe05a02000f2071030813c06e034017f802a0100071034013c07003701780a4011e00ae04001c40d005002780f806e02f014fc03c01b00d006482bc14e08804381a0091fe0fd07883a01ae0c9058026410e07002b7f835c1920b705a826410e05601b0062000ff07d03d81e40f1072037814407efe05f810407ffe0df06b832416e0b504c821c06c018ff07e83d01e20ef07483241780a203e7f0318150099044021c08203f01478832416e0b404c821c068028e1064826412c07902080e73818008003f818409e04602080e005f290700338198060018008001c008002ca40a004d018008001c008002ff03381980c005b02b815807902080e006c0300100023fc1bc0b7050027c12c08ef106802bc14008c044021f3015809c046821e000ff07e83c41d20d706482f814407e038f002b8150071034018009e04101c00dc0112e07002b80e2060027810406e029d805a826412c0880208086df15a41b40bb057028813c09c049010805c02200959306d02ec1680a204f027006929052821008802900a0030010005a8034014009e03801b80c005e0290100030011fa0f107703b01c20af0387e83c41d00d005802bc0e006fe0457d07002880c004201d0088039d80bc056829014202cf005402000e2068027810406e02f0148023c018007903881a00c204f02080dc06002f8003f41f40f407602f00da03dc003c81c40c204f02080dc06002f0060023a81c20cb05d02b01560a20450184097fa0da06a82b414009e04e826410fe00ce04001c40d005e027811805ff00f006c03401920c6057825811008703401236016a0a004c8258110018f807803601a00c905b82a014e08804381a0091e00a804001c40d005002780e006002f0148080010005,0x1e7e1d891c3b1bca1ad51a5819e8199f1956190018b7183a17b0172516a8165215ae1558151c1492143b13f2136712dd125311c9113f10c2104410150f980f1b0eab0e480df20d750cf70c930be20b8c0b360afa0a6f09e50974091e0877081107a0070906b3065005dd0594050a0480041c0392031502a50235019e014800b10000) else (0x7f835c15e0a004f826700150079034018408203701800bc052024b260da057027813808501778030016c0ae05402140f20700340184082030014e002a00f2068030810406e03001780a400f0007f83e81c20d706382bc12e07efd05d82c015e0a80520230058028a003000fe07902080e005e020afa14c09703801980ae05101800aa04f023811008203701680980420079483fc1fa0f1070035c19e0c906002b814407903001040700370168098040008003ca41fe0fd07883801ae0cf064830016c0b504c821810a07903001040433608003fc1fa0ee07003781ae0c005b02b813c08503f0180082038013005b5c1920b805b8280132094a003000fa07902080e005a020f1070032416a0990428180051fa0f107002d410a0600166d03381980bb04f027010c085028801bf41e20da06703241760a8050027810a02c0147e83c41b40ce06603241760a004f02140a202c9402a00e406a034010807003701800b4052022009002801140060020008203701800b403b7007f83f41e00e006b832416a08504001a00c005002680c3fc1fa0f606f03481940bd05d02bc13c09c04281fbf41d80b505782b410a02cf004302000e2068028013c08c02f014805800f7007e83c01c00b50548214100068030014009a030b803f41e00e006d02a413c08504001a00c005002680c3681760b604f027010a0360036d033817609e04e021409c006d706783241880990245f81fc08003f81d80d605e025fe83c41800b50428100059fc0fd07882f016a08503f00b3f81e20c905a826410a07e01474035c19209904281840a34e06702980dc06602f014009e04201b00b804e0220090028009c20c905b82d4132096042fe83c81e20e406802bc14407903480a7f41e20b5054023010a02c0147e83c41a00b003f81bc0d3c20c905b82a013209604280d0051fa0f106482a40fe06f017eb83401940c9047021810807f030817ff41e20da06703241760ad052028013c08c042da829410c08502300e005a029013005801c007fd07883801920b505202501100850300037381980ac02880b35019c0cc02a0147a41920b8052026412c0940428063c01d20c903c81a6e016e0af0548290110028ad014e094033815008a04301b80d005e028013c070030014802b5c1920b705a8264128018e8064826410c08403f81840be048b905b8264068028e805b82bc1320880430210051d00d006482a01320850300130090028fd078836819c0c905d82d814009e04280d8059d00b004c822010c08401a00b8058028e106482e01600a204c825810c084fe07e83c41d00c906002d013207f03c81c00c004101c00dc06802801078833c1920af0500230111fa0f1070832416c08502600dbf41e20a80428104068031,0x1f2f1ee61e5c1e031d5f1cd51c641bf41b901aa8199b18b517c2176c170816a5164f15d2153b14a413e5138112c2121e11c81131108c0fda0f770f140ecb0e670e110dae0d4b0cf50c290bd30b560af30a9d0a2d09d7095a08c3082c07a20766072a06ba067e0628055a05040494045803f5037802e1026401f4010f00b900560000))) else (if page < 40 then (0x1e00ce06002d00f207403881980c8061027813408c04202080e006e03501800bc04802200a0048015fa0f306d83601aa09402a77036c1ac0d006302380ac04efd07603981c80d505e02bc15a0ab0510278138092045021c0f9e00c004001f40e2068028013408203801a80c00415a02e20a804502100f206801a80c005200ad806b03541a00c905c02a014009904381e40d0056026812006a03000c7483601800b6054028013209604401e4070018fd064830413207902c8107c41920a304001e40c205902080dc06bfa0d606483040c005602a7e83c01b00d5064830413208703c81a40c0018f007403601ac0c104c82201080790348158031fa0d606a032418209904201e40c005902b0063801ac0d403c81800b37107c02000f207603a01a0071fc0f007002000ec07103401800ae04f01f00c2c98358138056ad00f007002a011408404001c40d0061027813408203801a80a402800afd07083601920c6060826410806002478032418209904902181080790348182000fd07083601a80d0064831813208804201800917009403f81e00ec06702f01600a8046021c10807903881a007003701a80c00520269402a012408604201e40d004101b80d40617007803041600920430210100071034014009e0309402a012408604201e40d003701a80c000d2c07e830417a08604201c409a0350180016e00f807803601a80d006483181600a004b023011008704001a00a80500247e83c41a80c105202300a802cd8064830415209904281e40e206900c78038015009704302000e2068030813c09a04101b80a400fe00e0054025c10c08003881a00c205c027810406e029003f803b819c0c105d82d81600ad04702000fe07603881a00a004e01c00dc052016f007002a010c08003881a00c205c027810406e02900b001ee0160078038010007103401840b8050027811c060020fe07803500f207103401840a804f02080dfe015008003f81e40e806802080dc06a029003de01f007f03c81d00d004101b80d7f81fa0f106d02d015009e04c825410a07e03a01a0082038df06d035816c09c04b82140ad2907801fc0f2071034013c0612907883601ae0d00668324182099042812004c016004001fe01e00e006c035c1a00cd06482a012808804281a00c0048fd07002c01540a404601800597105b01fc0f204101c00dc04c016b883e010007f03c81d00d003701ae883240e0060fe07802000fe07903881a00bc04f02080dc061fa0d0064830414008604201800a9920c105b82640f206102cf002a0108068030011008203801a80a402800c0040017801920c50300150099c00c906082dc13208503c81800b2054ff07e83d81e80f1074832417c0bc05101f80f8070a003000f206102080dc05f2805401a0070030011f403501800b504c82140f2071030815009e04101b80c0051e008503801840ba04d01e80e803dfe0be05b02c015e0aa054028811c08604200bbf41600a4049021810803f01b80b3fc1ae0c9057821810804eb805301e00e4066032418a08604202000be05002780c005bdd07e8187fc1fa0f6070835c15e09c04c824811407e,0x2385224521ef218c20c1201d1f901eab1e141dbe1d411ceb1c541bbd1b261add1a7919e219b018c8184b17ce1729161c159114ec146113d612e312801203114510870f880eca0e180d8e0cf70c860bc80b650b010a420984092108b0083f08100779070906b3060205b9053c0498044103f7033902c9023201c2016c00ad008a0000) else (if page < 41 then (0xfd07c03c01c20c905b02d013207f03c81c00d006002c811808203a01c006001dfa0f0070832415009903f81e40c00590240104070018e906c035c1800b4054028013209404401e4070018f006d033815c0a804f027012408504001fc0f207103401780a004601c00c2b405c419c0a804502180fe07103401780a004f01c00c005200afd07603681a00ce06482d015e0a8050027813809204281d00d004e02080e006a03000a70837c1b00d706a83241320850240063f41c20c904c82100f205902080e00312906001fc0f204101c00bc0414006c035c1800a004c822010c08404001fc0e204101c00c005a02000c7803501800ae04001fc0d00540280104070020fd07083781b00d706802640c1fc0f004081e4083fc0f006702d815c08003f81e40e206802f010406002ef006b83381920b405702a011e08704001fc0f207103401980bc0560240108070030017004bf81ee0f006c035419c0cc064830016c0b4057028811008704001fc0f206802f0120082038fe07803601aa0ce06603241800b605a02b814408804382000ec07002f0120082038f006b834019209904381e40d2059f006702b815007f03c81c40d005002080e00600290130023f81e00ce05702000fc06802f011be01e00d806b83541a00c905b82a013209504381a00ac048fd06b032413207902c8106b403c01c00a804301e40c004602080dc02c00efd07c03c01c00d806a834019e0c9054026410a080034018009003801b80c2800c004001fc08203c01c00bfe41c20c9054826410a04800c7f83f41c20d806b03241320860300158090018d806b034019c0c9062022010c056024001ffc1fa0e106c03581a80c904c82180c005702a0120031e00a804001fc0e206802800e006002f014801f0015008003f81a008203801800bc052020003db02a00ec06801f00e006e02f0148058011e00c004001c40d004f02080e006e0300178083f41e00d806483001500a2050826410e08003b01a00c005702a012008203800c7e83601a00c905a02b41500a2050822010806d024010407a03501600a400b0007e83841b00d406482801320870300150090018e005601c40da060026eee2be83e01e00ce06002d814408003c81c40d005902b813c08404101c00dc06a030017808b38198071028f8038015808003701800a004d02080d4060024f006002000fa071037014009a04101f00dc06a0309403f41f20e006a82b415009903401800820380180017c01c00a803c81a40c1fc0f005401f80f2069f005402000fe071034013c07003501800a400be00c005402000e2068026810407003501680a6000ff07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581a80d306903301960ca00aade15f413c09c0208087541a00c905c02a014009904381a009003801a80c00520180060016d814409e04e024811408401b0012b814409e04e021c05c01e00e0012520e006c03541a00c905c0280132087030012006a02400c002000bc00d506483181320600260123c015008003881a009a03801800b4052005d606a832413208702b0138098048ff07e83c41d80e906a83241780a203e7f033818008003f81d80dc05e028013c08c04101f00e0041b00b705a82641280880438063fc1fa0f1076034015e070fd07703981c80d806a82c015e0ad053028813c09c04a024811c08a02a00bbc019c0c005a01e40e807103301900c204f026811808404101c00dc06a03001780900440120050017f41d40e6072036c1b00d505102500a9fa0ea07303901b60d806a8310144054d806803241680a8052828811008402400d4052005,0x29b028b12800275c266a259c2483240623892325223f21a82145210920581f321e0c1d001c901bd21b621aa41a4e19b418c2185e17fb176416da1629159214fb147113da12db11e9114410fb0fd20fa30f0c0e680db60d6d0d240c8d0bf609fe09b208da086a07fa072106be063405c405470489042603d002de019e012100a40000) else (0xfe07e83e01e00d406703001760b605a02c015e0a404602000fe07903881a00bc05902301040700300077803380fe07903881a00bc04f02300c001dfc0d4067030016c07f03c81c40bc0540230104070030,0x288013b00b10000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2627 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (9219+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 9219 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 9219 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 9219 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 9219 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 9219 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 9219 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 9219 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 9219 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 9219 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 9219 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 9219 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 9219 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 9219 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 9219 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 9219 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 9219 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 9219 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 9219 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 9219 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 9219 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 9219 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 9219 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 9219 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 9219 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 9219 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 9219 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 9219 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 9219 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 9219 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 9219 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 9219 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 9219 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 9219 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 9219 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 9219 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 9219 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 9219 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 9219 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 9219 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 9219 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 9219 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 3, refAt (2624+i.val) < 9219 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2627) : refAt (i) < 9219 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_21 : i < 1344
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := seedPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
  · by_cases hp21_31 : i < 1984
    · by_cases hp21_26 : i < 1664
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
          · by_cases hp29_30 : i < 1920
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
    · by_cases hp31_36 : i < 2304
      · by_cases hp31_33 : i < 2112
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9219, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2627) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9219, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2627
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x273013c828c4019212fc86a1c136409ae07b906a181edc193a00ab097d84c0c25fe0e9286a1c1ee410f60d4301248039c1b43003906324350e0f7202d3098184bfc0f920da106a182a7c04da0ec38156803fa172702d3043e82d64094e087b0767836a4269207c901248039c04da02750167809bc04e60277007f80adc272200a5009e83c4c172607e903fe821e40f8213588648c44f4266606df0244c1224172d0c138497851a4210a04cf026982414113e0e3b043e8166c099204b505ac8498c09b204d7025b8357c1a3a105b08418223c05d2088d01768222408921329021b811ec090a04870824815d418260715036684d1c1dee06e68609c0b4c120a0e3b043e82d641d86102d04678304c00ae0f4b00768085c17ca0c9100ae800d4146200c9036243d2e0dea06c3077bc1ee42151005787678308c01da021705f281f5402ba015900ad82a641462006703f48015c00910c23843e81e8426f6066b03468308a1827113d036e81b041e4a0c13081243b0e05a60915046781f5c1dee050905a4835d6029e02c9086e415d61bea085b02ba42d26080604fb01c7836e4074303a101e2415d61bea05750761406360b2a14710a2a8125c125e14690842813641e2a0ccd04828227c1d0a06cf00c6826c412f2072b081081226015612fa80c6c16541e2a1471074285154092e092f0a348421409b206cf03dc82414113e0e3b043e8166c099204b505ac8420c1abe1139041481d8c0f9e121703ab84c840e9206b5025b83334111e02e9044680bb411120449038b842a42652043702448392414f60243011f8063403c6015905a48084c029d0ccd84978125c28aa090502ca8166c21061471043e8227c1c760d3b09f78098404ae0b4d06cb833d4210a044702228410c21c20ceb0266810cc0852088f00c08070c039209b1074281d8c0e5602f7024582d64227212630414833340eee0cc702c4816340e02040b02818010422a50ccd839581d8c103a0b4d086884aec01ce0701048a829dc132b133106944165628e2087d04828125c113e0e3b069d824bc28aa13ef066c8265405ba018100c38070c038e01c9085e81dcc199a0777025981654210604cd024f81d5c20ba10cb06ba81cac210e0b7307a5810ac111e070108a0826c4272606e9017b808dc1a5a10508843c24bc120a10bd06ba81cac113e0ba703bb812cc0b2a04cd025281dcc05ba0cd9043e838ec0ec610870949813440e020ddb09c084dfc0a760b5906dc8101c0a160e228865c24bc120a10bd066683a1405ba0cd9044f81b3c0f7210cb05b983d2c111e070104bc849140e5510cb849782414217a0e85036781ee40eee04b302ca81334093e075703b980b74103a0cd9043e8227c1c76076303e7842440dd208a908438432c1d2a09b104bc8155c05ee072b01f082d64252603250825c412c0e0110cb8374822a40ec6092f0259824140b2a04cd03b9821f4113e088f044681124086e1289038084dfc121e0cc305ac4421e125e0905085e81d8c0eee059503b98227c088e04450219810dc0852088f06ed84a2413621375038044176125e145504ca8061c28e2090500c0842f4092e13ef00e18071c03920ccd03bb812cc0b2a04cd024f81d5c0ee602dd040e8227c04d2131d084c8076c25ea111f01e9844ac20c207168666c1dcc120a089f071d837fc05ba081d066c8333428d60f4b03b183d0417b20d75011b8321c0e550f4b83b98417416e606e902158107c2282075687a0c1b3c0ee60679043d821f40ec6147705ec433360ee60cd90482824bc113e131d067a8410c21c210c684cac4fbc19b214710482824bc28aa0497082d851a4096204b704ca80454023e018308458432c1d0a076303bb82bbe0f9e148284cac5154092e092f0a34812d4096204af082d8519c28e2087b043e834ec120a13ef044f84214263a147304ca81ddc25da078703b6805c4108e0aef0a2683d0404fa026d04ce812bc096a0787025881db4108e0f410119808dc1aea07350565835640f1e087d034382414113e0e3b035282c0428e6077703a981afc210a04b7049781c84197a0ccd074a826c406aa035102438291c0892076102158222c119e102d093d81bcc210e0f4a893dc2a2c22820193090e433360e42087d044f8223c111a02ed044480b94089208f1021b85164122210870064833322263009300434421e198606f287a0c421c0f0d0aef882d81e1c125e1469025881db4108e1085098e8519c120a089f036c81ee415de02e9094284c5c090e07350224849ec1af2041f011681d84244e0a6d037982bc6169613508577c24bc28d21085098e812dc096a04b102578416c28ce0cd904828227c1c76147b039081b6410fa089f04478223405da0889017281124215208f1021b81bcc2096145884cac51c4120a1455044f851f4132a099d817483d02132b14710a3e8513428aa0d75024b824bc28d21085098e812dc0962105b0a3384fbc19b20905044f826541d2a09b101aa80bfc090e044904458233c0fae147f057781c542742099c8577c51c428aa04970497851a4210a131d0a3e835d4289a089f04ca826c405fe0905074a80d54090e044904458233c0fae147f025a812c4205a03510523851cc096e04af082d8519c27de0cd9071d834ec15de0763039481d5402e2024909da8212c2476027d05368489c169611308577c519c10fa084705ec8080c290602370166808ec107a110d086e805440d22066f035781c9c02420b01056a82b0415760dcb057782ac40f1a0ae7057882374290a1421078545216198606de8578c21f40cde0691058082a9c0d5e090505ac823c415e20cc5055781b7c15560f0b040a82baa28ff1455082d8519c092e092f0a3484fbc19b21471048283a7c2196071d0398805c4049200e709da809d404e6110d005081edc28fd09958a38851f4289a145506ba8125c125e14690a3984214263a04b7025a812c4095e105b0a3384fbc19b2087d04828227c1c76088f04468222405ca04490478810dc090e080704ca80d54119e07d708168521428fd) (ReplayFast.packedGroup 3 0x304e113e0e3b043e8132416b204d903cd8135c096e1217068e8416c10f60979017e8223c05d2088d017682224089213290467810dc090a07d708168304c192201ef06a1851d40e290d43810183ac4029d0c918389836a41dee121a8609c24141c76087d05ac8100c05a6113d036081b9c0f72020300a780b2402b210dd05c9c25d418d203c5049284bc20f37082d041484d720f33092f0a348421409a604d9026b8133c120a089f071d821f40b3604c9025a82d64094e04b706af8485c1a3a105b08418304c13620979072880bfc090e044902158224411161329013cc32441726079b03cc82c0404f20489039481f3c1a850279816981b1c049200e70136809d4059e))
def a0 : List (Nat × Nat) := [(43,0xda067030015c0a804f027012408504001fc0d005e028013c08c04101c00c005a006), (198,0xfd070832413207f03c81800b20540240104070018), (316,0x3f81fa0f807883a41cc0e407083741b40d806703301920c005b02d41580a8051027813809904b824811808a04402140fe07903a01a00c005e02e014008804101c00c0030016), (464,0x7b03cc17c0bb05b829812c036), (580,0x5b02a012e07f03c81a008203801b80c0052007), (698,0x3f41f40f607883b41cc0dd06902ec16e0a2), (714,0x1fa0f0070832413207902c8104070018), (972,0x1fa0f107083601ae0c9060028813208503f81e40e807003401800a004802080e0060018), (973,0x7e83c41b40ce06482ec1500a004f0214082031), (1226,0x7f03f41e20d006002c010007f03b01a40bc04101f00e0060020), (1230,0x6b82d41520a004c822010a018), (1399,0x3c019c07f03c81c40d005e0278118060007), (1400,0x3f416a0af05682140da02c), (1444,0x7b03c41de0e607202ec16e0af051025811e036), (1481,0x9403d81dc0be05d82dc15e0a804b01a007003601800a4010007), (1545,0x10007e83c41dc0ec07483841be0da06c035c1a00ce064830016e0b0050027813208504001fc0f207403881a00c00500240104070018), (1553,0x6d02b813c09c049021405c006), (1638,0x3f41c20c904c81e40d20590240104070018), (1697,0x6702000fe07103601a00bc050027811806000e), (1722,0xfe06702000fe07903701780a004f023010406e00e), (1744,0x5b02180ec04601f00e006e02900b0038010007), (1889,0x2800c004001fc0ee06f02080e0060020), (1952,0xad00f006a033815008503f81e40d005e02a0140070030), (2085,0xfd06a02ec15a0a4046015005c02c), (2200,0x2680b403b81d007e03c01c00dc06a014), (2365,0x6ee2be85001e00cc060028810007103401540a004d022010808203a01c00d405a022), (2626,0xfd05d82d81600af052023006c02c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x767042383dcc1ece099f066c80be4086a0681033f81a7c0d3a0b0103a681ae4159a089f03fa84a9c1caa0b8b038d8155c250e07050733808dc045a0f5f050b80d4406aa072f0a1a8038c13f20a31023780324019e0b8508bd40af60efe0767042383d9c133e0cd9017c810d40d02067f034f81a741602074d035c82b34113e0bd90101808dc059a023b0116807240fea07dd095382e2c0e360557088683d7c250e121d050b81c14035a072f00768054404920853015e407260efe0cd908ac8321c23ad018d8a2a8227c120a0d3b00c6802d4017e00bd005884af41d2a0b8b017e82e541325018d8482824bc28aa13ef024b806340312018b040d8005c030a105b0a34812bc096204b500e4821f410fe085d074281ddc0ec607cf018580b4c0b360d1d090b823c40eae1321089c820a41c3e07c9038b82a7c01fe00e7039580bf4266d030b8497851a40962085d03b183a140f9e105b03bb812dc120a089f066c81dcc099a030b05ec81e6c2906023700888321c0892072b044780f3c26cd085d844f8109405d60449042bc11ec1aa5079b843f81e6c1bfe0f4083cdc24bc113e0f1702128411c0b32053505cf40c2e28ce0cd90482824bc113e131d06ca8418c088a10e103b9813340eae088f00ed8520426ce06cf088e84c4a0393018d00c28062c0312092f0a2a8125c113e01c902cd83c54242e09e700f1c10d4200901c98a2a8125c125e018d00c4851a40962105b00c28005c1036018b09f78336428ce064900e482d541df6077703c381db4086a02f90a2e83d9c1ee60f170903825340b32076105e481f141ca6070a80e4c5154031a018b00c28125c125e01890a34812c40c92105b0a33812dc096a017f000b8206c1a76090509f78072403c6079b021a80be416ca0d1b0185851aa0f371467066c827fc093e115901e780bf414020911098440c2e0c921467066c8206c113e0435017c83dcc250e030b090380f3c0666136705c3811bc05ce07d702478092c0f361159037f81bf404060bd904d782c9c01e207c503e38506a0f3707690343c49f40e0d06498182810d4099a120702cac50cc241104cd83b18211c0ee5030584fe8211c13fd01e3882d8519c19b2092f0a34812dc0962089f00f180c14093e02f907b38322c0aae030b817c810d428ce081b044f84a1c0616146a824fc519c13fa09ff09d08264a06171467066c8206c113e0435017c84a1c240e117508ac85192060b105b0a338078c113e081b0497851a409620cd901bb812dc120a136701e880f2c06160f6704f3827841e2e049d070480c1206ef0999036a81b342316023705ec40c2e19b2081b018583f041cf20d6f07de827f413fe09e108ac8080c17b20a01011b809f40476022d07a38321c175a0c3506348012c048e13388185c33641036089f07b9830942506094d05c38137c10ae030b08ac81bec0d1a14628185c206c1df20707038e8464c1869030587018227c1ece04470222827fc133209e104e6810cc08f6042308ac831fc1b720477050080d8c09ce056d048780dda03c7081b04978227c060a030b00f1810d41ece0f73024f816641e2e13d4824fc2534086a1287026f851ac12a6040b8237847ea03c709e700f180bbc13c20e0904cc4078e13fe130904e68456419e501c98a3383364092e089f012b84c7428ba10e104fe827fc24fa01db0423845fc140201c789888265a031b090504978515427de0497044f838ec28e2087d02ca8166c2106018d008a8045c023e018700c180464023a105b0a3483c54242e04c906af83a140eee04b5025b8129c0ec602d305ac81f3c038e10ef08b9835d40e5501c783ab82414227207c904148201c1d0a076303e780b4c0e920699033c81ad40d9e0753069f80ba4111a02ed044482054102e071709948392421520a7b00f182174047e014100ac804f4029e012100e1c084c1469018d82ca8166c28e2087d04828125c113e0e3b069d824bc28aa13ef066680634103a02dd00c08070c038e01c9085e81a1c0eee04b3026681e6c16b2040b026c8247c19360cf5097a844dc07a60649088081c5a08170905044f838ec10fa092f02cd842f40eee04b3026682d64094a0c81024f81d5c1d0a10830367842dc0f720d3f05b9813fc1116088f0711816341d8a130504d88102c0a86072b038080bfc28810d3f874281b3c0f72089f071d81d8c0d4a113903e7825e40f920a09081041e6e0966059b0482824bc113e02f709bf80c4c111e1345063c8326c1c7a13f10959815041e390687849782414217a0e85016e8207410f6089f034381e6c09b2091f064d8358c21ae0c9f0831833d41a7e042b0656810dc23fe07570276843cc0f9e0c9180a78057c16ad079b849782414217a0e8502cd8420c113e0e3b03a98223c268a06a483a9c1b3c105a0905044f826c412f206bf824481caa0d4b0e85036781ee410fa02e9017281c5c11e20e09089c41a1e1d0a02dd040e82414125e089f017b80c4c250a088f038b84d1408920c9b03b1810dc0d9e12bb03dc81c04213a0915013cc22d417dd018d8666824bc092e14550482816540b3610830a38821ec10fa089f071d834ec27de105b0a3483c54242e04c906af812d4210a04a705ac8135c09b2080703cd806340d7e06a503a981a1c0eee12ed056581db40ec206d90580805c41ab207cf042181ee40f1e027904d8825e41ca20487039a80f9408920b97099f810ac028207c9009e8282418270121090e409e605d213b280c6c241428e2059504978125c28aa059b08418357c28d204b5044f838ec10fa04c905ac8421409b2079b090b83474199a087b069d84fbc05a6018d00b8809e40fda07f109ad84d7c242a0e0903cc80ba4250a1317024481ca41086130283ccc1c5410860712813cc2414125e059b08418357c28d204b5044f838ec10fa04c905ac8421409b2079b02698135c099e04a7025b8485c1a3a105b03cc8304c27e202ff0243811240856089104458223c2652027907284304e125e14690842814840a3a05270169824140b36108306af812d41825) (ReplayFast.packedGroup 3 0x9b1834f834e40d72074d05668373c15fe067f034081b4c09be0c3b012c8152c1362116d025f81e0c16b2072f06438317c24a50b59836983094068212390382426c6031a099f069c84fbc092e01790a1e40c2e1ece095707b982534113e0b8b08bc8155c09bd02bd8a2a8063413f60f6707b98253428ba077f04cf81a740d3e0d39035c81d34159a0dcf057f80be4086a0f0d09f78125c113e0767042380af4061609a305b2849fc229a072e84d1c1e0c0efe084704cf8336413f6043503d1819fc0d0206d3061d81e6c0e0a0c25052884a1c0e5e033b062f8154c1346004b0081808b401fe0993879e8214e21460e2283cdc211c2501030b80c68125c27de1455069c827ec1e1a145d015e81e0c0efe))
def a1 : List (Nat × Nat) := [(198,0x3f41c20c904c81e40b2041), (225,0xfe07203781a80c805a027810807402200f007002400a), (227,0x7402bc132088043021006c028), (228,0xa003c01c00d7064830011008704001fc0d00600280104070020), (241,0x1b00d706a03401980c9044021c108048), (316,0x6803241600af056828013e085), (350,0x1fa0f0068033819209904201e40c00590240104070018), (386,0xf00670218108051), (389,0xf006c035c1a00c9053828013208703c81a0090018), (443,0x78035c19c0c906002a011008404001fc0f206801c00c0050020), (517,0x1ec0d806b83541920c504b025410e056), (591,0xfe078033816c0a204302100fe0790340178082030), (614,0xf006a03380a8051), (714,0x780338198051), (804,0xf006b833819209904201500a2048), (835,0xfe078030015c08003f81d80e005e0278104070020), (850,0x7e83c41b40d406703241800a80500278132095049021410006802a0104070020), (863,0xd405b02a012e07f03c81a00a804101c00c0052007), (937,0x3841b00d406482a013209403f81e40d005402080e0030007), (972,0xce06602d00a2034), (973,0xf005402000e206802780e006002f0148080010005), (1065,0x8003fc1f40ee06b81f808203f), (1067,0xfd06f83601ae0d50638310128054), (1070,0x3f41be0d806b83541a00c904c82140a8048), (1225,0x2e010007f83e81e00d704001f80e2068028010407e030), (1233,0x56807e83c01d20e407003601ae0d0064830015009604402100fc079034018009e04802080e0040005), (1240,0x1fa0f007483981c80e006b833c1920c0054029c142099044021c10808003c81c40d006002c81200820380180080030012), (1452,0x1c00d7064830016e0a8053822010e08003f81a00c004101c00c0040008), (1545,0x1bb8afa0a2027813409604202080e8044021), (1608,0xce06601b80d805e02e014009e04d023011005a00e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc25019d80cf40e5e004b0081808b4257201c9007f803f4044a0a6d052181f4c0f0600e9006e83c0c07f2020b010082d2c03ca0d3d057580dc424820aab0557829341b920ab9055f82b0c159e0af704a7830a2006f0681033f81a740d3e0d39035c81d34159a0dcf057f81b4c1876142b04cf827ec05f2043507868125c113e00150953834ec0e36010d07af8296c045a13f1073384612000f018d034e81a7c1a7206b903a682b341b9e0aff0a2a827ec05f2043503d183c340cfe068109f78227c000e018b040d8005c030a0f6707b984e640f8a0037026c82d9409ba0cd904cf81dfc0e0a084b08ac8394c229a0767065381cba006f018d069c83c34000e018504fd8515403160f7309cc81f140ee2041d065a83d9c02fe001700088206c0026069d034f81ae40e9a0acd06e782bfc05f207a309f78125c113e06d307c4820b41362071b001b8133c035e072f00de81c141ee20cf908ec827b40fae12b880dec1cbc0da6082d07c4810d40f460d39052880cf41526004b0081802ac01fe01bb812a80282035f02ef0369820b4113e0c25064480f2c0e0a076709088353c0faa08bd0504848d423b1003784fd83dcc196a07c507b383e241362071b029b80bbc0da6082d04a680be4113e099f03bf85054109606ed01f8800dc035e076707dd8155c285a12a101db406be0e5e077f0369820b41f1209fb021a81e8c255609a3062b82944067a13a6801bc1dfc133e06d304168227c184a0c8903828394c0ecd00078a2a8063413f602f9021a81e8c1a720f0d034e84fbc092e089f015e8001c022e011f00be8060c0232011d03b8847ac006e04d9048f82d9424fe044b038281cbc035e033703b3827b416a201bb06f881e0a037700e3041180b4c26e2132d0124849bc021602c5054f834a418c20c6b03e88130c037601bd07d240cde10460c8506fb827a405b212cd03c1406be24fe072f017c810d416ca070500718208c0f460681033f81a7c0d3a0b0103a681ae4159a089f03fa81f74102a08170953839540e36046f04fc8123c09260783012580b4c265a115b097c832f4066e121d05be827b4101201af0263400de13f602f903d183c34113e06d3069d820b4006e07670459827b41912072f062f8012c020609e903c1812fc22c212508644c1e8c05f2089f04f681b4c105a0c2501a081c140096010309b8849340f0500378369820b423d602f9021a81e8c0d02069f001b81cbc253e0705048a829440676033d00258040c13d2078302c98140413f20ded0230833341bea0cc10a05814c4080e12ac84f4c0b4c13d100378369820b4113e0c25038281f54190a129f050484dc41ebe0783096581c6a000f02bd00c681a740d3e0d39035c81d34159a0dcf057f8515413f602f9021a81e8c1e1a067f034084fbc092e089f07b383dcc1ac60f890369820b418760cb5069d83224184a00070382827b4006e0c9d008184dc40f060593025f838f41a4704ff087e43226092e145500c6834e41e1a02bd044f827ec086a0d6307b383e240d02067f034e81a7c0d72074d05668373c15fe06d3061d83dcc196a0d3b04168133c05f213ef039784fc4117a08c908ec83dc418be0c9d0081802ac00de0a93007f8095405b202df0169802840f060175097083fe2152700e7007481e0c12c70593071e810160a020e228003c06340ece04970a2a834e41e1a02bd044f827ec086a0d6307b383e240d02067f034e81a7c0d72074d05668373c15fe06d3061d83dcc196a0d3b04168134c099e02f909f7830940e0a07d506f781dc424e20179020280b6405be02d3016b81e0c1c7a09f90705812ec000e08bd04648330423b2052d086080d0412c60c9d096182a4c011603e5037683f940e35000783b8827ec0d3e12df072a81c6c000e0c89069183f62080b09fb07b9849c4113e0c25038283c34086a0d6307b383e240d02067f034e81a7c0d72074d05668373c15fe06d3061d832d41a76082d02698133c05f20df303c18164c13f20e0b02a0812ec1d6208bd04648330423b2040501a084ab4193a10c10081801bc12c600fd07fc80f9c258a1395077bc03340e350eb183b881a040cfe069d034f81ae40e9a0acd06e782bfc0da60c3b041683c3413f612df072a81c6c18fe0fa907ec8486411e608f50850437ce113e0c25038281b4c105a0b59054c82e1c020608bd07af84b7c0e350def8369820b4113e1207095c83d7c0e360d3f8177850321a7709fb017c8227c0fea07e50953839540e36000504d8432d624be0427065a40af628aa018d04fd80be4086a07a30340819fc0d3e069d0580834e41e1a074d035c82b3427de0497044f8267c0efe145d015e80454022e017d00c180464023a0771069f822cc13da0d3b05b2849fc16a2070503978038c1e660f3503c184564040a0249097c434ee13f607a3017c8227c13da077f04cf833640da60df3069d83ac40e5e0c5f00258040c045a01c9011281e0c0a23051106f743ac60da608b303bf83364086a0c2501a082d640e0a004b03c1808b41c9304bf0918437ce13f602f9044f81fd40fca12a7072a835d60e3602f104d8434fe0efe099f066c827ec05f20435078681d9c19160d3b05b2849fc0e0a143f0397434ee0efe099f066c80be4086a07a3034081a7c113e06d303cd81c1411620c25052880cf40096010301168072401fe0225053681e0c2146020b05a5827e408c20ccd046183304248206ed091384782199b02f9021a8227c1caa13f106f94322e0ece077f04fd80be4086a0681033f81a7c0d3a0b01078681d340d720acd044f81fd40fca07dd0953839540e3602f104d882d9424fe0705039784a241cce0209011b808ec197a0153061ac2144243909b189cd81b4a057b145500c6827ec28ba077f04cf84fbc19b202f9021a81e8c092e089f07b383dcc129a02bd0459827b4061607f504d882d9424fe0b51038281cbc01c600ff008382eb40f06114d081c84962175b115905cac1f8414cd09b183fa8063413f607a30a2a80be4113e09ed04ab81dfc133e13ef066c81a741361) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa23012b8075c03a60107005682d2c03be01ef0053803fc01421221040a8005402ea0fa5038d801cc1365003780c68001c125a075b049581d9c1262099f09f78336413f61455046084764274608cd046381fe411960681033f81a7c0d3a0b010553834e40d72074d05668373c15fe043507868125c113e06d30a15830ec282a06ed001b81e6c0e0a) (ReplayFast.packedGroup 1 0x56c24ac0ece093104cf84fbc19b209fb0a2a8230423b213a3046381fe405f2043503d181d340d3a06b9044f82d9416a20333038281cbc0faa0209007183ccc00ca))))
def a2 : List (Nat × Nat) := [(3,0x1fa0d006482641080790300164082038), (27,0x3f41920a804c82100f206002c8120082038), (86,0xfd07003441920a904c82100f206002c8134082038), (221,0x26c0b604081e40b203e01c00dc04c016), (514,0x8003fc1f40f106b82f815e07e), (648,0x3fc1ae0d0067821c0de04e), (1201,0x1fe0fd07883a41ae0c905f02bc14407e), (1240,0xe005402100d0060022010407003500a0030010005), (1268,0x14006001fc0f204101c00dc060020), (1353,0x7e83c41d20e006b832415e0a2030010407e037), (1482,0x9702b80fe07102880dc05e026), (1494,0x25c0f006002b810007f03881a008203801b80bc04c020), (1562,0xddc57d051017c09604202080e8044021), (1605,0x1e00e006c035c1aa0ce064830014409904202000d0060028011808804101c0084030008), (1626,0x6b83401920c504c821c08a005), (1638,0x3601ae0d506983401920c005b02a014009904381e4070018), (1681,0x8003fc1f40f106f033c16e07e), (1693,0x7003601ae0c9054026410806803001100820380108060010005), (1695,0x6c035416e0b504c822010e018), (1722,0x3801aa0b4054026412a084034018008804101c0030010005), (1785,0x1c00d7064830016e0a804c821c10007f03401800820380100060010005), (1828,0x2e00ff078035c1a00cf0630238100071034014006002f), (1915,0x1c00b403e818008203d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8590404824fc1756026d015b820ec167a023f014440856113e0c25017c810d40f460887016e8207416fa0b8704f6822f425be0e55023780b9c13f2048f024980edc1cbe0547029e806ac153200ed093e836e404ea0d29033b81d1c0d2e06b3038a8216404da021504c240096086a12070708821241e22082d044f8309412620f6702698135c099e0f73017c8221c05ba081d001280d04067e0c9d047f8240402060c8301db8498401de09b3077d40ede110a0883044381aac0df6066b0346849d4076e0afd0574823bc254900258788820b4113e0c25017c810d40f460887016e8207416fa0b8704f6822f425be0e55023780b9c13f2048f02498397c0a8e053d00d5836e4098e0859047780edc01da1371093e834a402060275073881d1c0d2e06b3038a808540092026d001283b62076f088504418221c1ee90211849883dcc084e05f3021a8481c0c02089f06128176c1ece04d7031a8134c099e061d017c817040bf2088504418221c0b9e05fb03078170c05ba064309c1820740bce061b02f8835940c22079503cb80edc0fb607eb03f681eec0f4e07a5036181b2c0b8a05bb03e9822540682033f02e48248c042203110a0680f0c077603bd01e084c4c0bc205e302ee817b40c66116d08fd8417c127604bf02618119408c6046d066081904258206d904ec818540c0e0db903178498c19060edd0301813e40c7201cf01028189c1b1601cb03148113412c2019502fe8174c0c7605ac8108c227c184a06c3017c810d4110a0883044380b74103a02ef023784afc13f2048f024984b040db20547025c8130c19060edd06608073c04ea02c5010880854100e126300e5809b4056e019500c88090c047e0bc68491c10d4240e06cb044f8309412620f6702698133c1ee602f904428220c110e06cd04ec8164c1f0212e102a0827e41bda098106f1811b408d20db90660837540b02085904918138213b306c3096081b64042e0edc83e9c227c184a06c3017c810d40f46081d05c3827b4117a06cd072a811bc13f2048f024981b640a8e037681dbc220c0f22088503c982c040f2a043509038227c184a093107b38134c099e0f73017c81e8c110e02dd040e81f4c13da033f048080edc0d8606cb0411821240f8a09d9018880f0422da11fb049d812fc09860cc109608201c190601cf054f8072c0fa20aeb80cb806441c6909d984648230c084e02f9021a8221411060887044f80bbc05e2046f095f827e4091e0493072184b040a7a04b908be837d419820a49036040ede12620f7303d180be4113e09ed019f8230c06820427021a8481c184a0f6702698133c110a08830443820b4193a010301db803f41532069f0188850340782116d08fd824ec097e04630236811a41982072106fa8498c07ce00cd02bd41f4e086a1207044f8309412620f67026980be4110e02dd040e8484c0fa606c3036681b2c104607d503e282a7c1906118b0960803bc1367059307c0837b4129b0de3071141f4e12620f730213810d4240e089f061283d9c09a604cf017c8221411060887016e82074105a02bd08ec80d04193a01030641803f4067e08c301db8498401de069f018880eec0782116d08fd824ec08c6046d0234833041bea0db9093180f9c1316058102bd80d9c0b2600d1037941a7e1262089f0177811bc13f207210a008382408e300cf085540ede105a0103007e824c4110e089f037e81f14076e140d037a850041c12115c81dbc0bbc05e20c67037a40cfe05f20435044f839541716046f01e08123a057b082d09098109c113e0c25017c810d4103a08bd03eb84b7c1caa02f10237827e4091e049302a380af4067e07c503b081d5406ef01ab093e40cfe105a0b29054f8008c15320720815ec1bf40dea07c5001182ca2026b02f904428220c05ba089f015e8232c1256092d096f839541716013509f880f840a9a0f8b0787819e41bfe0773036781d5c0ec60717000284f6a026b02bd046084764113e08cb05c580be4184a03d101de80f040682033f08b6847ec1276013501bb83c3c0f7606ce81bbc230423b2089f046582e2c0782116d049d80cfc077a03d106128395425be092d049582334118e07f9066c8220c05ba081d07c580b9c08d60471026f8250c1296094f06da80ddc1e220ef9070881a7c22b20efb0716838cc098a07d3091380eda0fa7081d011b808f401fa01cb01f38065413b1069f837a8509427ee06db04ec82924019e0e33007e81c2c0a9f023708c140dde118211d901de80f44125a092b03fc83364110a0883044f81eec26260377036a81b2c27ee06d907e6827641c5a0d2c809ac45b411960e55096f824b4125608cd046381fe419b20883016e82074066e0f8b017880b9c09be094304a58253c1b6a0135078883be41c22004b0a2d808b41df612270716838cc076f0a4908cc404d6103a013501db81b540d9a06cb02a5c1f141ca503b780258040c153203b703b681da40eaa071507198505414920f9e81dbc1e6c0faa12b703ae404d6103a0707036181bfc0dfa06f50025806a40f8a002300e6808b403960b09009a829b2066f0f0f03b981b3c0ec6079b038040af619b202f9021a8221411060887016e82074113e0f6707b98253403be13f1045e8476412ae04df02a98155c0a9e054b0188845b423f6093b0237833040cf20dff03b981b3c0e56100509318213418760c5f00258040c045a00fd05368351c07ce129080efc3364110a0883016e82074113e0c2500d783c3c0cf20dff03b981b3c0e02084d08ac81ddc1c160c3b03cd837f2035f0f7307b380be4113e01af08ec84a0c037b055702a58102c062101af87b38227c117a08bf045d838641caa05570a2b405d6030e018100bd80624113e026907c483d9c119608c1049884b7c171611d901f080f041f1600ad83b9800de03b606ce8003c063428aa0d39034f81a04159a06b9034e819fc0e9a09fb07868373c15fe00070465824c4125a075b03e2802b40da6142b001b830ec022e018b00c184b7c1caa0d7503b8402b6031a00070496802b40eb5) (ReplayFast.packedGroup 2 0x90101db8232406820931017c810d4110a0883044380f0c062203bd01e0845b423f6093b0231811b408d20cc106fa8498c09f2059306f1843040afe066302c5413e61cbe01ab026340f0e105a02f903d18221c05ba081d0177811bc13f2048f02498397c0a8e053d00d582a6401da127d06dc8131c020e02750162801ac0cee0747034b81acc0e2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x44d04b0804ec1316005906968466209f3088704428220c1b860e110237811d4091e053d06fa836e40af6044d0696804ec00b2119881e1c227c184a082d010a80cfc11fe) (ReplayFast.packedGroup 0 0x2cc13e406220e0301dd80ef41b72))))
def a3 : List (Nat × Nat) := [(3,0xfd06482641080790300164082038), (18,0x3f41e20e006c035c1aa0c906002dc15009904382100f2068030815809004101c0060010004), (27,0x1a80a803c81c40d2054), (44,0x5301fa0fa07883981c80dc06d03601ae0d506783301960c606282ec16e0a7051027813809904b024811408804381f00ac054028013408802b0128060018004), (86,0x1e00d405401e40d2054), (154,0x7e83c01c00d806b83241800a804c821c10807903401840ac0540240104070018), (186,0x35c1920c0054026410e07903481840b2038), (215,0x3c01b00d706a83401920b7054026410e0790340158090018), (222,0x1f20e906c035c1aa0c9062826412c08804381e40ac018), (239,0x7803601ae0d0064830016e0a804c821c10807903401840ac0540240104070018), (264,0x7501fa0f107003601ae0d5064830016e0a804c821c10807903401840ac04802080e0030005), (266,0x3e01cc0e406c035c1aa0c9062830016e0a604c821c10807903401840ac04101c00c0030004), (350,0x1b00d706a83381980c9062830016e099047821c10808003081580820380148060010005), (411,0xf006a033815c0a804202000d005401c00c0040008), (415,0x6c035c1aa0c906282dc14e0a004c821c0ac018), (443,0x7f037c18008003f81d80c204f02080e005e020), (475,0x2b813c09c043821005c004), (481,0x3f41f00f107303901c00d806b835419c0c9062830016e09904382100f20680308158082038014806001c004), (568,0x1fc0fd078829011807e02080f406a02c), (677,0x7802000e2068028013c09a0300178080010005), (679,0x5041e00ce05701fc0f20710280104060029), (847,0x7e83c41b00d706a832418c0c506002a014409904b025411808404001f80d0056024010407a0380148080010005), (1001,0x1b00d706a832418a0c005b82a014c09904382000c205602080e0050018), (1190,0x2000ff07d03c81e20e406b82f814407e), (1397,0x15f41500a204e01840ba04d01d00a004401e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89f04ff8213403b602b3046182324067a01a304c782a2c19dd01a38480823fc119208c304cc827fc03b609e701458278405fa02dd040e811b40f720e0900d18273408d20b5504688235c11aa054104fc8354c1cee0433021b810b408460c7f02628376c13fa096909448280406c60e6b0914411b61f7a0d6f07e082a94234e08e70474819941efd01a384ff8213405ba099900ed8207422b20a0104648230c117a09e701458278405fa082d044f8382408d208d1046b83ed41aa60cab063f8279403460103011b831a4044a0c570103827f40726042d01dfc0efc091d01a384e6827fc109a02dd040e8320c01fa00f1006783edc252e019100d182d2c13dd046984e68278413320db708d48228c09e20a8904b440cf6119608c90461827fc13c20999041681eec13060e090081808b4139a0cef007e850ec14d9032b85a584a5a0567002504cc827fc03b61455000380624030209e701458278405fa082d016e8207427de0497044f838ec062602b3019e815040656098f0641834641a25032b84ff821341332082d040e8469c06560aa50500825d4288a01030116842941e7a0e6707a2827f2067b000700c48125c113e0e3b00128266413fe01db042682784105a02dd040e8515427de0efb08ac828040656098f08d0851b41399032b84f0826641b6e11a704508228c154a07b9070482734121e11a901be830820567099904ff8076c109a082d016e820740f76098307048040c045a09cd0641803f4044a0a6d01fc82d2c06560541079e8429405660cc907a2834c413fa0db703cd833cc17c1032b84ff8076c16aa11a105bf8315c1b6e0a0104fe822842089028b817784c5a048b01db04ff824c419ea09fd017e820b405ba081d05aa84c54266212bb069582804266a053d07d38131c11d208ed06db4084612620497044f84a1413c211a3009ac263c1a2d002580038061c0302017b00c482074031a145509f78125c113e088704418221405f20175009a824c41ece04cf001284fc4117a11d90108819e41bfe06cf0395830ec105a0f71062f8327402060c8304f4803a412c607768108c227c026a093107b380be4004a13f1045e84764120208ff02698135c099e0f73021a81e8c110a0883044380b74103a120701fa808441cbe0f11070884704105a0f710424806ac067a032b00278507401ce09e900858073c04ea02c500e580654032204690124834a4014e026d015b828641c0608390438814e410be007f0434836e4048a028982b080a2c0511046984f480b1404ea010b0073811bc08ea048f01258152410b611b906948029c04da02b7041c8217c00fe086901dec0a24051602448195c212405ba081d008180734190609e900e5803c401c20691033781c940d5e019706fd40846026a0025044f824c41ece02f909f880fd41ee6042702f9810d4240e0601045e84764120208ff04648230c09a604d7026781874110a08830443817ec05ba064309c1820740c36079103c981e540f2e0b010108838dc0d8e06cb05a9821240f8a12c1036c84704049201ab03188185408d203bd0641834a40f4e010b00e7809d4058a0c6b00538072c04da02b704fa820e410e20a1900ca806440a720869056f82b9415da078d0558837740f1e032b01888380c08ee03e106fa836e408c20561092d40cae0db211ff036581b1c120208ff04648230c117a02f904428220c110e02ef023781b140656048f012182ea41f8e0949010981b341b160c4506e083304025e13730706813ac232104698960817ac110e0e37017c822141106060b02e18179c0be208310411820a424ae062902ec813ac08d2031101f080fc406e6038309fc80d8c0a5a0db902b98380a08d305d5036c82d4c0b9206c70443838dc0c8205e5031a80be40b8205f902e78183c1aca0611017780bc408de047502f081b140b7606090247818bc20be0e4305d48171c2322096908dc8259c0972093d01c180d940c7205dd0302817fc0c4e142281fac24c41ece04d7026783dcc05f2043504428220c110e089f02c983e0425c209f90230811bc08da0469066080c440b0203e501f040ef6109206c7021a8221c05ba081d044f84b040db20c8308e080924021601cf016282a7c035602b700508029c03960811041c82baa0423043509038227c026a093107b380be4004a13f1045e84764118604d7026783dcc110e02dd040e820b40f760f71019e83274020600fd010880c4407c2053701fa80ef40b260f810970827e408d2058081dec20b40f7608bd08ec80cf4193a010306418073411fe08c902698135c099e02f9021a8221411060887016e82074258e03bd0282813e40e6a116b03b08381c248a04b90424811f4072904f98282820b4117a11d9019e8327402060c83096380734119204d3026b8133c1262043504428220c110e02dd040e8498413d211c1065080e540e4e04b90424811f6198201cb01b482864089b0e0306dc40ef6190602dd040e803f41066088303c8822140f260b0103cb81e5405f2043504438484c077a07350565845ac0ec20e07007283564098e01cb03c7820240787019706f540ef605f20435016e8207413d211c103948338416de0a1901ddc11f408ed021184168040c01fa07bb02138481c05de02f1034f827a40e1a0727002cc008c23290025809a824c41ee60f67021a8221411060887016e82074113e0c25001283c3c0cf20dff03678401424e20701061d820b4248a005908ec80d0424c20c9d03bb8040c1c1612c5007e81c5c019200cf084e850041236129704e940166110606cf033c822141bfe0c3b044f810d4200a0f0f044380b74103a08bd045f84b7c1caa0717084e850041c120fd9047a827ca004b089f0612804d412620f6702698135c099e0f73021a8182c240e0427010883c44105a002503ed80854067e03c30926823fc120203b701a0822540fb607e30708821241e22082d017c8221411060887016e820741cbe0a9900768040c020e014700e783b7400d6004f04e18085c19420c4506c58072c19820dc3050c8065400b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe3b0108836dc0fda084904508382423d209e48122c068c126200250a2a8001c0312018104f380a2c13c202fd04cc820b4030e017b016e82074031a13ef024b8227c04ae0f89089d833d41eda10e102118484c13ca02110710822f4119208ff051480912034700250a2a8001c0312018104f380a2c13c2099900c3805ec05ba081d00c684fbc092e) (ReplayFast.packedGroup 1 0x23ec429c139902b3800380b74103a13ef001282664105a145500c48060413ce028b04f08068c048a0e25017e8125c113e))))
def a4 : List (Nat × Nat) := [(18,0x1fa0c9054026410e08403c8164082038), (44,0x12904201340880350148050010005), (154,0x1e20c005182000f205901c00d4060020), (209,0x3f41e00c905b82a013208403c8164082038), (264,0xf106483001500a004c825810c08404001e40b205001c00c0040018), (290,0x3f41920b705402641080790348164082038), (324,0x17507e83ac0f807b03901a80b403a), (325,0x35c1aa0c905b82d4132018), (345,0x3f41920b7054028013208403c8164082038), (405,0x3f41780ad05202840da02c), (414,0x3f41e00d806483001680a8050822010c08404001a00a004802080e0040005), (477,0xf707a037c1b80d806b8354128054), (478,0x7d03d00f807b03a81c80d406402d0150074034), (479,0xd806b834818c0bf05c82dc12c056), (481,0x1bb8afa0a203081740b404d02100e804401e), (506,0x1fe0fd07883601ae0d5064830016c0a8050826410e08402b0120070018), (550,0x3f41d40e607203701b00d706a8288128054), (564,0x7e83001680b0054028812408c043021010006801c00b0040004), (566,0x28813c09c043021000c004), (574,0x5001fa0f10600290118086042020008203801a80c0058020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe303ea80824044e0b4b00f78273419c60e27018d838fc211a008308a483f24168601cb03c780154034e01a106f5801b400020041055241a36046e010b071d836dc11460fab040e80b741a4209e104ff821340bc60997065f82d440d1a02f1074a80c4c069202ff0050803a42712039500f783eb20d1b0b51071d836dc1b1208ed046d823ac103a02dd04f0827fc109a05e3033180c3c06b202ff051681a320f2b139303ca41a3613fe084d04f08265c103a010900858073c046e0083005083e8c01960791034681e5e034201ca83cac27fc109a02dd040e842942296039500d08064404160fb300e54198e1b6e0d8904768236c11d6081d016e8278413fe084d02f18265c1f7a0d6f073c83f0416a20349033180424021601cf011b83e8c0f2201cb00d3806841f6e00870038801cc146a079383e3826ea0f2309e104cb83ef41f82019700c882b7c15ca0aab055781a34014e0071003981bee149a0fc90355c37240d3f078f054741a3613c20fbd06b7839e41f8200dd007283edc146a066b80398021a0cc702dd040e8320c151613888301c27f413fe084d066c80b74103a09e9098a8080c02ba01cf011b8055c044e05fd80978072a0bc709ff048b82444139a0e0f07ea828020b4b09bd0678836da077f09ff066c8207416aa00e7098a80df604060d2881bbc0094000e018700c0805ec031202dd040e8063428aa13ef024b8227c086a02f905b2849fc1ac60cd90014822f411960f730a2e8455c0622037701be81dcc0e02084d08ac850fc2726077703b1808dc1cb9037d844f80be4117a08cb08ab80c441ece04d5021a8346c1fda0f7306b18336424fe0b6504428220c05ba120704d0811bc08ea047301df847ec13f20493025c8130c049e05a502a4833041292096501be84e4c04ea026d02b98176e244a071c82b9c3f4c1a5e0fc281bec20740e0e06fd037a8213427ee0f0b0657815f406fa06da8014c061c113e0497021a8358c19b20189093f80be416ca018100bd80b74103a12df072a800a403460377020980efc0ee607010a1f81d8a077f02f9021a8227c240e046f08fd827e4077e04928209c1e8c113e092b08bc827b2077f0cd901df8104c0eda129303c34104e110e02dd00d585182077f02dd038381bfc0e1601a90a3240dde05f20435040e845a40e56073102378213422b209f9039a4068e086a089f07b98296c1182100108ec400a603120e55096f8061c113e0497021a8358c19b2127f017c82d940302017b016e8095c09ba145d067a81fe41182092d08ec82d44005201a303b981c0422aa076280d1c10d409ba0a5b067a8227c1ac60cd9017c82d94110e02dd040e811bc13f2049308b2806ac13d200e70a2f808dc1a52021b08db400a6086a0a5b017c8207422d211670395811bc13f2049301bb81cd2004b000700c38060402f60189016e82074031a145509f78125c113e002504cc820b403460997019c83eac0052093101df80f54118608c9047f824040b5a0a6f0209811b40f720b9709228040c14020c8304f4803a413be0b548209c265c1332089f02d6829bc105a09e7016e820740f76047d092280bbc0a6e0a0102b9836dc11d608a50451832fc082505ad84988133c184d04138500824c4132e02dd040e82d5401ce024909958104c1a52050901ca415ce1332082d04cb849141402093104f38239c11ae08d3046a8354c08ee0423050c815840b26050104fc810cc087e0ddb029883a2418c60df482b0c2664105a099709228280405ba081d05aa827a401ce010300e78104c00960ce1062f81416194a09fc81eac2664105a0e3b06db8469c137a0915050083f8c248903bf824b84fbc28aa018d0003806240302018700128068c103a02dd04cc820b4132e03390014824c4113e0fab04f38095c1f120cf507b6827f413ca03bf04648328c0a0a03d50289c229412ba0e2e8282c20b422120503050081f54248503d584988207416aa1331007384cac1a5103bf80c38060413ce0f8907b6833d42426025704988265c1332082d00c480b74103a0497044f838ec04220db7017f826f4122a0a01019ec4e4c048b00e3069b400a6113e0fab04cb82664105a02dd040e827fc109a01db012282324119608ff0480800a408da07b905cb849140206022d05008320c13d20225007482d54051f051301c9829bc086609570223400a6119208c304cc827fc03b6084d04168279c05ba081d044f81eec067a028f0177814dc139a03f101df80f541b6e08d7046a8354c08ee126506558109c1432002904f2801240f8a010300a08073414120b090641803f4027a01cb04098202c01ba085106c340f560f7608a305f0825a416960029052e40efe139a03f104ff82664105a09830116829b416960be101b8836dc076a0fb4819cc060413ce090704868263c14260d19068f8278405670537093240916113e0e3b04cc827fc03b6084d04cb820b413ce02dd040e836dc11b608a1047080acc08da07b905cb849140206022d0500827a414da024505aa82d2c13c21387094284f0c1ec209e48159c227c1c760db70451822841f56099904ff8076c109a099704168279c1f7a0fc1016e820740f76124505008091413c212850177814dc05fe0e9501ea800ec16aa028f04e680fc4121e0be109c582d2c134e10a48147c26640f7609ff000f85054009209e501168400a007701db04168321c01ce024900818042c046e0275013680294014200490521829b410be0871001d80a3c14bd0245845182284133209ff00ed820b427a20e090081808b4139a00fd05368243c1f6101a3801282664105a000700c08279c030e017b00c480b74103a018d0a2a84fbc092e089f017e80a2c13c201a30122838941f5602b304618232411fe0901023e811b40f720e0904e6811a411a208d707da8354c19560c7f04f284284109200cf007e8040c02ba01cf06d58012c1402033903db81ec419720a9f077d81414085a03bf065241416109209fd027cc2f5c02620ce0823ec24c413c20999041681eec1306140107048040c08f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa4301878376c072a0b4b017f813841cf600a90735836e400ea05e38231816960a760c6280d0c263c1a31006d84ff8336413d2023704c7825b41f2e0db6802ac001c06ee09ff042684fbc19b2049700c48060413ce002506908278428aa0a1704cb8227c1c76018700bd80b74103a018d012b8097409ba01db00eb8074c19ea0f6d04fe827940bc60cf102d2836dc118e08db04518238400aa0a0109c98038c0faa0209008380424046e1153011383c6416a20b4b00f7811b406ba0ce303e2828b4251e07a5004140156113e0e3b06db83624114608c708d383eac103a02dd050b8348413c20cd904ff8213419ea09fd07b6827940bc6099701df83ef41ade0fc103ca8041c021201cf011b83e8c0d1a) (ReplayFast.packedGroup 0 0x319818c83cf414da))))
def a5 : List (Nat × Nat) := [(18,0xfd06482a013208403c8164082038), (20,0xd706483001520a004c821c1080790308164082038), (29,0x3f41f00f4078030016c0a804001fc0f207102a014008404101c00dc068029011008002c008), (42,0x3f41e00c905002641080790348164082038), (54,0x1e00c906002c0140092044021810808003f81e40d005902080e006e020), (208,0x1800a304001e40b203801b80d4060020), (209,0x1b00d706483101520a004c821c090018), (290,0x14105b01d808203801b80bc052016), (327,0x3fc1b00d7068032417c0b605802bc1500a2047022010c06f02400dc05c029), (345,0x7e83541780b50590290132034), (396,0x17009b03fc1fa0f007303601ae0d506502e016c0b005782b41540a90528288140099047022010c08404001c40d005002080e006e03501800b804c018), (412,0x3f41800a304c821810808003c81840b203801b80c0052020), (414,0x30016c07903b018408203801b80bc052016), (443,0xfd064826410e08403c8164082038), (446,0xfe06002000fe076038817809e04101f00e0060020), (479,0x7f03c01d00c9060026410c08404001d80c204f0240104070037), (490,0xf106c03401800a8051028013208804302100f2068030810406e018), (521,0x1b00cf06482a414009904b021c090018), (574,0x3f41e20d806483001680a8051023011008604202000d004802080e0040005), (636,0x2c014e070033810007f030814009e04d023008001c00d), (642,0x7882f815e0a6043021009c02e), (649,0x1de0ce066032c09e04d), (688,0xfe07883801800ba05b02a013c08604201e40d006102e0104070008), (697,0x4001fa0fa07803a81c80dc06601e40ea035), (722,0x3fc1f40f4079835c1a40b2), (726,0x3c41ce0d806b8324110048), (749,0xfe078037c1980c005b02d015208e04382000f206802f0104068030), (753,0x3fc1f40f4079835c1aa0b2), (766,0x2c00e004001b40c205e0280134096020), (769,0x1e00e807003381920c004c821810807f03c818409a0480230104070037), (817,0xfd07803801800b905b02d01520a7051024810c08403c81d80e8066032018409e04d02080e0060014), (821,0x13405a01d00e603c01c00dc06a014), (847,0x38119d41b405a), (853,0x70232583680b4042), (893,0xc420da05d01c80d4066032016808403a), (968,0x15f426c13406d02e816c0b4051027010c08403b01d00d406603201840ba04d02080e004c014), (969,0xa082700b804d01e008003a014), (970,0x5001fe0fd07803801800b005782a814408e0460218108079030813c09a04101c00dc06a030), (971,0x16007002000c205c02d814009e020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2dd040e82d5422e601a5007380924281d00d384fe8136405ba081d044f80bf4216203cf01458234408de097d04f0836dc11da08a3006982804104612bb03ea82d540b260541062e81244098a014f00ae80744190600fd00e5803ac03220fb68069c25f409b2081d053e820b41c4200d302c9826241bb605010206819341c4500d38196827f4103a0b5508b984aec034a117101cc8131c058a040f02488151c0569005f802a823fc119608c90461822f406ee002500038061c0302017b00c480b74031a145509f78125c19b201a104cb8017c044e0a010069824241216098f04084089e13fe084d066c80b74103a068c8069c27fc109a089f04f383fac05ba081d006984e1c044e08d1046b8234c11d2066507da8354c13f203d30655810cc085a09e104f28376c01120dd50785821640a16118904e640c7e06c604e08113c265c13fe0cd909c384a4c109a09e7016e8227c1b6e08a50451832fc16a2032f06ed8089c0216023705368290c1e7a0b4b01ca813841cf60db907358118c0a760c63010d80f4c1342039f018dc0bfc0151022784cb827fc19b213870949836dc11460cbf01978376c109a09e7016e84294072a050b06dc839ac08c6053b06318086c05de03d307548380c19560427050c827942282079505418273204370db704758265c170609e08069c265c13fe0cd9044f82d5422b209e9011b8089412da020704fe83014085a0cf5022d80d34114a007587da836da00bf037700d08265c000e09ff042684fbc19b20025044f8061c030209e7024b8015411960feb0480823fc119208c3045e83ef41ade0e7907e0817ec02f6060f00c480b74031a145501348095c04ba04dd00ed8075c03a60cf10917818d419ea0f6d02228438413fa09e501df8180c0c7e005f050084e4c01c6020903ea8041c046e0b5f011383c6416a201ef023680d6c06ba09cd01e980c6c280e09e0802fc10cc13fe0cf106ed818e413ce042702f9817dc13ca09fd03028076c0b9a04dd030f818b40c6205e50426833640c1605c309c180b740bce061b02f881844113e00d300828051c046e0fa3003a8234411ae08d3046a823a40cca0fb502de818240b8205dd06ea80f4c0bfe05e104f08417c0112050b002f81384169604e701138175c041205d30313818040c56064306b281764197e039505a880d241cf605c902e3833b40bd605b909c28185200bf036301b5827340f9201ef00648017a011308d5046b8376c06690075844f8279c19b204dd04ff8076c19e2043304fe8279401a6023700e780574028e010b0084804141bb6063902fb8109c0c0a01d300eb8265c109a0fbd06b7839e41f8202dd06db8469c114600750071808240faa0a2501138054c270a0b4b00998273419da0b5d094780c6c13c214070552801040f5600a0803ac279413fe01db04268279c0c16007509858278403de0b570177814dc07a60a1901888120408ed007584f2827fc03b6007501e98272406b209cd018f8467a00eb105f04ff833c41b6e08a3065f82d440b9205d902e9822940bfe084d016e827941f4605f303008076c0b9a061f0316818c403a601d704cb817940c5605c3032184e0c0bce061b02f8835940c2205e101a580d64145a05c5010d81894044e0b4b00f4807bc0c7605d5067180224010600750178817740b7a0311017f8121c090205bf030b818240b61021b86c48228c11da08eb04f28265c109a081d010d8082c072a0e7b005082d3c062202f103c8825c2069709ff0678836dc11460cbf05a88213405ba0fa300e98075c0cc60349067681f241af6099707de835bc1f82021b010580e541cf600a70038801cc00f2007d05a18300201a70ddb04cb827fc05ba081d09c98429401a608a306db8235c11aa0fb501e982784151609cd069e80cd61b720e6b02d24034e05ba09ff08528265c2726081d007e821341022079501ca82d44261609e101058142c03de00d30177814dc07a60db9011380ee40622039f011a80bfc014501a1800380ddc13fe084d09f78336400aa08cb0464822f4030209e700128062405ba081d0a2a8125c113e10b101458234413c2033500d0836dc1146080703d8827fc109a02dd040e80cb410220237011280d2c16aa0f3d0419c103407350811864184e4c01d203988403c207405ba018900c08279c051609e1066c80684113e0497085880bc4079e09ff07de835bc1cf20fc100c38097409ba01db00eb8074c19ea0f6d087080d64262209fd04f2828b427fe0a00819ac0ddc28aa000700c48060413ce028b04f08227c092e0025085882344079e02fd04ff8213427de0cd9002a8232c119208c3045e8061c02f602dd040e8201c066a023704c7808941b6e08a504518204410270a010733808341c9d081184ff80cb406960b550405c150413ad034b88ac846ea066b03cf017e827fc109a0cd9044f83fac05ba081d0641803f4151600cf04e6833bc1b6e08a305f0845c412d20b4b027382d5404460ddf011d82a74066a032d01a5836e414020cf5022383e9c13fa0437026282892100f03770a2a8001c0312018104f380a2c13c2089f024b80094216208d101e780bf413fe084d09f78336400aa08cb04648230c030e017b016e82074031a0269026e8076c19e20ce5067a83db4088a10e1053e8458c1f7208a304fe8279408de07d5010484aec16a20edd07d982d5401d60541024881314144a01cb00ae8064400db0fb7007e40156000e018101bb8279c004a0189016e85154092e089f071d8285c1a42099704f0801541262091f04de84fb41b6d005581bb8125c000e018900c08279c004a0d2104f085154142e0997016e8207427de089f066c827fc109a005500d083eac00da07b1850081a36272611590a1f808dc16aa09fd018cc3b4c1f7d006d81bb8001c03120497044f838ec27de081d016e85154004a0a1704cb8060413ce0d2104f08336403420db7045182284114a0fab002a827fc109a018d0488801b416aa13870949826f4197e092d05a880cbc13ca0f0b03ca827340216023704b48451c0631) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd63021b810b4030209e7026c83db42426018d00c4805ec00aa08bd04648232c11fe0feb02d68326c13ca00d304cb806840b260427016e820740a020a770298820c40112033904c64022609d609cd02718164c13ca042d04fe8484c13ce089f06ed83a241bea0e6b00448118c18c6021b017780f4c13420e030243828640b1a127906704068613fa) (ReplayFast.packedGroup 1 0x177c2784145607a703d283edc1ed60e0504dd838fc03a301e5051a4022600be13ef00038009406ee145500c38227c092e))))
def a6 : List (Nat × Nat) := [(42,0xfd064828013208403c8164082038), (47,0xfd078032413208403c8164082038), (54,0x140060028810c084040016808203801a80c004001e), (58,0xd805c028813208a0440218108018), (68,0xfd06482bc13208403c8164082038), (105,0x1fa0f107303901c00d806b83541a00ce06483141800b705802a413c099047021810807903081580a004d0230104070018), (208,0x7f03f41e20ce064830015208604201e40c20500230104070037), (232,0xe407103681a80cc05a026810807402200f007002400a), (269,0x2d81680b3051024810c084), (275,0x1e00d7064830011c08604201e40d006102080e006e02f), (375,0x14109a03fc1fa0f107403901a00b4052828813808604201e40da06a03301700b404d0210104070037011008003c0120060028012005), (396,0x17007f83c01ae0cf0648238100071034014009c030), (397,0x26c0d705b026412e03e01c00dc064026), (399,0x7d03b81d80eb06502bc15a06a), (1029,0x7f835c1700b7057829812c036), (1033,0x2e00f006b83401940ae047021810808003881bc0d0050), (1049,0x7f83b816e0b005782a814c08e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc10219812ec0a8b0c7506dc40f46118602fd043f821f4113e042d05b9833d41122042904478330c06220cc101e8812e409be048d82a2812320c9b02fd007580d2c103a0cd9043f821f41102089f0755825e41d0a067906ff81dcc0d9e0717044782234111202e50426830ec213a1345070481d8c0c0607770326819960e02066387aa825d20c9b054104b480bf419b20cc301b18103426fe08f1025d81244091a0cc90233810cc1e7a0db9011b813c41519060383b181dcc109a087f06ff806941e8100eb843f821f411020f890056837941d5500d38a2a80bf4000e018d044f8034c079e00eb04648285c1b5e04e780c281dc201d700d301e78227c092e145500c68001c0efe03b9017e8267c27de04e700758206c030a077106d78424c1186058b838d80c74181100eb824b85154000e018d03bf8034c09ce089f01dc821f410fe067f034e82c04206e074d035c82b3405fa099f09f7833641102097301a5842c40fea08bd04618232c0e360a4504478223405da02eb03b8805e403060ba709a2831e4089207670268810dc0f9e058b03828037e04120e670944808dc047600ff007e8054c01d600df0065816c610a20dea82c5c40dc0ece07cf038d80f3c0efe02fd04cf8220426360fcb037684ea4198603630771836e40a7a04670248812ec097a148303c14139e113e04dd00ed842b421f500d3844f8125c28aa018d000381dfc0772069d043f822040d72074d05668373c15fe1037033f80bf4133e13ef066c821f40da6142b061d8034c119208bf007681c14121e06ed01938206c030a0e0903b881c6c077f03cb06d740c9e10fa069d043f822040d72074d05668373c15fe067f0369830ec113e034b04bc81c6c148a02ed0854403b60da6077f0a2280efc0f0500d380c6850ac28aa02fd00038125c113e00d3045e82304117600ed00c5806140ee2002506d7403b601a608bd00c6850ac0da6089f024b85154000e077f01dc840dc05fa099f09f78336401da0eab04bc81c140ee2088f04ba8060c268a022d081e4034e28aa018d006981e0c0a820007043e81a7410fe0881035c81d34159a0dcf057f819fc0da60c3b0a158227c092e077f01dc840dc05fa099f09f783364077e0705075e8103401da076700c58206c02fe018503e781dc4212e042501758260409ce08cb04968325c26fe075b084881bb41aaa0d3d0193823c41b72050d09204139e084a109704408227c10ba0d9902248332408660f3d0285836e4164e094f0207c1f2c181103bf836981dfc12ea1039075040ee602320847042581d9c0eb60399820f82dca01db018d0a2a8001c0696071b006981e0c0a82142b036981dfc05fa099f09f78336410fe087d04408125c113e040d01bb803b4119608c7049683aac12f2137f03ad81dc4111e088d01728509402f206ed09d48330c06c608f1080e812ec091a04910220810cc08ce0db9042a813c4180e0c4c81bbc1e0c081a071b02a0821f40d3a087f044081ae40e9a0acd06e782bfc0cfe06d3061d822f4117608b504bc82914111a02ed0172842a4190206ed09d48330c071208f101b5c12ec0b0900ed80c681dfc28aa00d303c183af40ece084702068001c0696071b02a0821f40d3a087f044081ae40e9a0acd06e782bfc0cfe06d3061d850ac05fa099f09f783364092e089f002a81fd411860e090376803b402fa018303b88302413020bf30660808b406c20e67079e80e5201db089f024b8001c00aa018d006981e0c081a1455075e80d2c0e3605410a1580bf4133e13ef0021826a401d9034b817484c5a01db08ff03fa81dfc0ece084703c1821f40d3a087f044081ae40e9a0acd06e782bfc0cfe06d3061d833641c1206ed0076834b4067300cf025d803f419920335811b83cf201db06ed043e821fc11fe07830480832041186103703b381f3c0efe089f00768022408920437017781644173e094b019384a5a05df084702c58069e198e01a1826283d4201130891021f8330c13f200890246403b60dda087d043f823fc0f06090106408230c0ece0881044f8418c088e044503ad810cc1122042909d48330c252e03630771840741b720e2f0404812ec0ade10688069c0634285606d303bf8001c206e13ef066c85154092e089f00338034c0e0a00ed00a3c1f3412ea003501028282a00cf069d043f822040d72074d05668373c15fe087d033f82c04206e0cd9043d8062c10360185003382e6c0ee100d380c6850ac0da6069d0003821fc110206b903a682b341b9e0aff043e819fc1602077f081b8515405fa099f09f78336410f60497044f8068401a608bd045c84a140ece0067038d8211c028d01a18a1581b4c0efe074d033f81ae4159a099f066c8227c119607f9049584a140ece0067038d8051e17b20203011b808ec045a110d098c806b4243900d380c6850ac0da6069d0003821fc110206b903a682b341b9e0aff043e819fc1602077f081b8515405fa099f09f78336410f60497044f801540fea08c300338034c0306011903b885114084a02eb0145830241b5a031106a981c6c129e03d10230840c409be0cc104a880386080612408069c5154085a089f024b8001c00aa08c303fa806342856077f017e8267c27de004303b8805e416e60cf504488107c0852088f098f81d6c262e03d1042581c6c09be0f0b02a281bb4091e048d06618022612760ee28033c19fc0da60c3b0a1581dfc0e9a06b905668267c0ece084703e782f6404060237011d808b4164e00ff007e84c64101a00f1002fc03842165005585dd825e2008702fd044f83aac05d608c301888009607a2104c8003c063428aa13ef024b8227c000e081d016e8062402f6018100c38009406ee0fc1073c835bc1f7a09e7002a822f4119208cb047f824041fd6005f06b1813640b5a0c9b021b810b41eda04270909827f413ca00d304cb806840b26008905008208c0faa1393007183174020e010900a380574131e1153067383c6400ce014f06c18054c16a200430236821b4037e01a7054a825dc0f8a03d3054f80bbc026d) (ReplayFast.packedGroup 2 0xf3d07df81d8a0673034b017e803ac0c9a08cb002181c5c103a06cf043e821fc1bfe0679061d83824213a0773042683a14120208ff046183364113e03d103b18180c0f9e077702a08103419020089022281124086e02ef02c882e7c09e2094f052484a5c06720cc08044c232c118608bd043f821f41102089f0448810a40112096906618111c06c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7170447821341876109d09a28243c0cca0762819cc08b412e90043817e803ac103a0cd90326822f411960043074281dcc0d9e084d019c81c0428d6097503bb808b41cce) (ReplayFast.packedGroup 0 0x10e10fe087d044f803ac008608c90755825e41d0a067906ff81dcc0d9e))))
def a7 : List (Nat × Nat) := [(3,0x7e832413208403c8164082038), (18,0xf006c03541a00c905c82dc15009904602140d0048), (33,0x3f41e00d806b83241800b705a02a013209604282000f206102b015009004101c00c0040018), (42,0x1b00d005b82c0140099047022010a018), (47,0x37715f414407f02f813c08404101f808803c01c), (51,0x7803801b00d7064830015008804281fc0f206002c8104070019), (68,0xff07e83d81b00d706483141600af0568284132096042815809002c), (105,0x1fa0f006482dc1320790300164082038), (111,0x6ee2be83c019c0c005102000e2068028013c08c04202080e006a030017808804000e), (112,0x3b81760b705782b411c02e), (117,0xf006c035c1920a804c825810a0790348150090018), (118,0x1e00e006b832415008e04001a00c005001c00c005e007), (163,0x2b815007f03881a007c03801800bc052007), (208,0x1fe0f0077837c1ae0ce04001c40d0050027811806000e), (211,0x2000ff07d03d81e00ef06b833815e08003f01c40d0050027811806000e), (375,0x10007f83e81ec0f006b833817c0af04001f80e2068027811806000e), (403,0xe006c035c1920b7054028013208503c81a00c004101c00c005a018), (410,0x14107f83c01de08003881a00a0030), (412,0xb882a00d003801800bc052007), (421,0x35c1920b705a826410a018), (437,0x7f83e81ec0ee06d835c17c07e), (443,0xfd07003601ae0b705a02c015e0a804c823c11008503f01e40d006002080e0060018), (460,0x6c035c19e0cd064822010a048), (476,0x1c00d806b832411008503881800b2051), (479,0xd706a82dc16a0a004c8258110085), (519,0x3541920a404c822010a00d), (582,0x7383781b00d706302dc12c056), (627,0x1c00d403c81800b2019), (674,0x3d81d40e607203781b60d806b828812c056), (709,0x1c00d506482a413208c04402140c0034), (728,0xddc57d051017c09604201d008803c01c), (769,0x78035019c0a804281fc0f20680308150070030), (817,0x7802a0100071034014009e03801800bc052007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10503fa8230c11960de505d3811142132122f0870818340ee208910447817cc086605f700bc8171c06b2035d02de83d8c0c1e03070198817040b92016502ea81bb4275203c701c280d8c06ca0cc106dc80e0c06fe05d90717817440ab604670313817b40bfe06390304802240c82078301968080c01ce117f00b3850bc036e0613031d83da20113053b0044405961dbe07ab00cd4050e0efe0917048881bb40e0a01ef009ec01041ffd010580c68001c206e1455008d8034c09ba0cf503b381f3c0efe01db044f8125c0772004303978267c27de0cd9077681c6c020a070501048010401c60a23003282d2c020e0f43051840416031a1455000381dfc01a6011b012e8137403b60eed00a181dc40e360cf503b38227c20c6075b00e98075c04ae049701dc8010c0e5e099f09f783364027a10cd063c810cc086e08c104638059417e20c97074a81bb40646034900f7803241522143107cc8041401d20a3080b2c3bb4206e076703e781d6c0e5e077f04cf8223405da02e501ae80cb426fe02c302c8805941f5e01fd80fe8048c1d91016583ad81f240e3600c90198840dc0f9e087d043f819fc0d3a0b01039781d340d720acd04408145c04b20109076f8021c0f56007100398066c1f9201650567826ec20e10591843e821fc1902076703ad81bb4275203c701c180dfc06c608f107118423c1c5e04bb0506815bc0ae20ef2812cc32f401fa0a8b07a181bb409e20258828bc1c6c0e9a06b9040a8205c15be0ae3057381e3415620ab306e482ae4157e0ac3056783f2400e605170061832f40aa3010900434145e0fca071b03ad81d34159a0ac5056082aec1b9606b9090e82b740326012101e3807bc0192106481e3c330c0dd902c3838d840dc0ece07cf043e821fc0cfe069d058081dfc0e9a06b905668267c110202030161808dc04760cbd04f48054c186a014e8196c1c6c0ece087d043f819fc0d3a0b0103bf81d340d720acd04cf822040f06117f00d680b0c046e0cbd090e827a2058700e7038d81dfc0e9a06b903d0830f41f460b4b00f783d0c1462010900418021c00630031003982d02027b0eed038d840dc0ece07cf03ad821f410fe067f034e82c040e5e077f04cf833641102089f02158224411160429044780d7406260331019780bfc05ee106b00b4805b4027a085907d183fa403fa012306dc808dc047607e503e4805440a7600ff09d48131401d21066809ec1cbc20d6075b043e821fc0cfe069d058081d340d720acd0440804f40336025903764066e20d6106105458066c0326010b06f58039401410259843e821fc0cfe069d058082a9c0e9a06b9044084ea41986038301bf80d8c1b720af7029d82b3c1992106d025d823c2027b075b039781d340d720acd03f28205c243a107100c980484159e013d07e48051402df00730051405b60e5e077f04cf8080c01ce0c6b0085808d4215d0169839781d340d720acd03c18080c01ce0c6b008580b0c13d20c61090e4050e0e36089f083181d6c092e03b9021280bac1b2a10b905fa8325c02da016f00b481bb4064600c905fd8050c010500d3844f8125c28aa018d000381dfc077200430397840dc133e13ef066c821ec110206d30a1582e5c0206022d00698062c103601850033803fc0ee2078300748038c084a02eb079e81c141aa6108f02248296c118208cd060d80e4a01a7018d002181cbc0da613ef066c850ac000e103705cb808b40d3a087f044081ae40e9a0acd06e782bfc113e04970a2a81dfc0772099f043d80964119208cd045f8034c01da077103828060c121e06ed091381d6c083e0d9f09a28112427e20767021b80bfc0f9e1452812cc06340086072f036984fbc19b2142b0003840dc172e022d00818227c092e145503bf80ee4133e087b0440809640fea08bd0465827a401fe00ed03c1803a40e0a0f3d01c9829bc0866095702258111c084a018303b840966031a142b044f8125c28aa000703bf80ee4133e0043039781b4c27de0cd9081b82e5c045a0a6d0112802ac007200d303b8805c40306032d017f80bdc25f60783079e80f1c0ece0b73025f84584083e088f09b481d6c1d2a0591012c40f1e0f06077f0a158267c0da60cd9081b82e5c045a0a6d05b682d2c00de0103034e821fc110206b903a682b341b9e0aff043e819fc1602087b044f81f3c25521453008880f1c14b60449049681d6c26aa1227038d81bb4197a147b01fbc21fc10fa0881044680b941986037104788033c101203cf890e803f2078f142b03bf81e0c1e7a089f04488107c0852088f03ad83a5426aa1227072881bb42752037102aa80d8c07ee0ec68196c1dfc16da072f0369833642856103705cb808b400de087d034e821fc110206b903a682b341b9e0aff033f830ec133e089f09f880c3c062612850831833d4111e088d017680b940e3603e103ad81d9c2152055502a8807942552096d010581bb427520c4d03c180d8c26fe0ec68069c06340086072f036984fbc19b2142b0003840dc172e022d005581a7410fe0881035c81d34159a0dcf057f8227c092e145503bf80ee4133e087b075581094147602ff097d81e0c01a6018309a281d9c0f9e145300888296c240e055703ad8096626aa03e08069c227c092e145500c68001c0efe03b9002181cbc0da613ef066c850ac206e0b9701168267c01560eab097d81e0c1e7a02ff051d80bac084a0103001c81a7410fe0881035c81d34159a0dcf057f821ec21160d53024181204199210a3007f802840fba02590a2980f84022a13550a0b4010e031a099f09f783364000e087b043f821f428aa0497044f80bf401a6081d00c4805ec0302018701a58010c079e09730858822f4118608c904658223c111a02eb09a28111408920e85033c837fc0ee60717026681d8c263a04d1021b81f3c07a2077702a080cb40e020209073384a24046e01a9085282a2c199206e904b48257c0a2d032d83e780cb426360c3b020680f1c1f320039011282c8c046e009d804e8320a07a301a50a414010e0696081d017e833640085) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x185070f81dc418da06ec8082c06340efe01db00038034c09ba13ef066c8267c206e004303978227c092e145501dc8046c20c6075b067a81d9c02860eed038d8417c0bc207cf0302818040b9a061f012e818b404ae06310134818d40bf601d300eb821f410fe067f034e82c040e9a06b90566817940c86062b04408179c0c3605f106b2818440b86) (ReplayFast.packedGroup 1 0x20b00430397840dc133e13ef066c8046c09ba01db0831833d40eb6076703e78050c1dda071b00828206c002e))))
def a8 : List (Nat × Nat) := [(24,0xa403501980c804201b80d406602c0140094044004), (33,0xfd078032416e09903c8164082038), (68,0xff07e83cc1b00d706483141600af0568284132096042815809002c), (78,0x2800c005b81e40c204101c00dc060017), (105,0x1fa0f006482a01320790300164082038), (130,0xfd07803801ae0c9054826411008503c81c40d206002c8140082038), (158,0x7802b8100071036014009e04101b80c005e007), (178,0x37715f41980c005b028810007603881540a004d022010808203801b80d405a026011008001c007), (180,0xafa0fe070030016c0a204001e40ec071030013c08203a01c00c004c016), (182,0x1fa0f0070030016c0a904281fc0f2060028013c08203801a80c004c016), (183,0x13605b01d80e603801b80d404c016), (254,0x17106701c40d6050027813408c00e), (483,0xfd07002ec1600af05202300c002c), (487,0xddc57d0a0030014408002d010808203c01d00e0060022), (488,0x3c019c07f03c81c40d0061027811806000e), (507,0x1bb8afa14007e83b01800b005782b413c09904a823010a080021010407403801a80c0058022), (651,0x2be83f41c00cc06002d01600af052028813c09c04602000e807103501980c806002a814009e04101c00dc042014), (680,0xa082d00e803c01c00d4064014), (712,0x3fc1fa0e006b83381980c705802bc1520a7052027813808c04281f80c002c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87b044081f3c0236078300cd803240ad60f0b05458107c02120237013a811241de2022505368290c1a8e026d021b8025c00e2087701008079c1db6009507e4812ac16220acf03f180d4620de107080cdc13441186087f043e81e841102089f037680c5c198613a9066080d8c09760db9029d8119c092a0491021f80c0405c1016d80228232c020a00d300c681a74000e087f044081ae40e9a0acd06e782bfc113e04970a2a81dfc077200430397840dc0cfe099f09f78336410f6087d0831833d41b2a0c79022381d6c0ece07710447810dc0f9e018500bc805c402da071b097780f4c269a0c3b001c80c4405fe0b2280b6c227c119604470219831e4111e0891067a81d9c20c6075b05d38230c0fea072f03bf840dc133e0cd9043f821f411020f0b037684ea4078e03630660836e40ab6019b018883714210202ff02458121c0706037f00b6816140f05019b837681dfc060e03dd00448046c0f05004580828034c113e04970a2a80634000e077f01dc821f410fe067f034e82c040d720acd04cf84fbc19b207a1044080114022e018b00c1826740ee2071b07558109405d60ea7051d8354c17ea10930240811840dda07e5040a8205c0336044b01a88291c05c2075b045382db42696114106b5808e40277084f009d4066e125a0c97016181d6a008b010500698227c092e145500c68001c0efe03b9043e821fc0cfe069d05808010c0e5e103704cf8220427de0045026a8134409b6019b038281f34008200e3074d81d9c1256042d05b982244083e088b02128223c119e0771045b80614133a031302b580bfc2752107301a9831ac040a125481a9c1d9c0e0a0783025f83a7414c20cc904b08407a0337010500698227c092e145500c68001c0efe03b9081b8267c27de0cd9043f821f41102064d03b381f3c0336081b000b806140ee2109306f381c6c0dda0d91084881d6a0337018d0003840dc113e04970a2a819340ece07cf00698011409b604d1026a804140d3a087f044081ae40e9a0acd06e782bfc0efe03b9002181cbc0cfe099f09f78336410f6087d04ce81c6c0b22017900b8815640236019b037681e0c1876003901ab80d4c11520cc309bf8376c1d2e030f09d480b9405fe03630478836e409760467029d81254086e044105918233c1e7a038701c24193622420b7280cdc125c28aa018d00038034c008a0591044f826740e360105002181cbc0ab2019a82c8c227c20ea077082acc227c28aa0007006982674008a04db00828125c031a077f01dc821f410fe067f034e82c040086072f03d08220427de017102b58107c11560559077580b820ad70171038d803240efe074d035c82b34133e075b0913808dc069e0cbd00b5849ea0ab304d1026a8220419b2099f03bf8227c133a071b026d8046c0f060ddb09bf8032410fe087d01768222405ca034f05368489c1cce0f3d05a581d6c125a0c43076d83ad4119e04490478815ac086e0407084780e14061e034d097880da4124a05a506dc40e1618a2048b02c240d3e046e027d0119806de1462113101364066e09b604d1026a806340efe099f09f78336410fe087d03d08220428aa0497044f81bb41152031706f38330c2752077101b1805e402e20db9008d81e0c26fe0ddb029d806dc1d7e014301708110c119e038701c48066c1c450143829d821fc10fa02e50181823c409760c748022c041401a6089f024b85154031a000703bf80ee40086072f081b8267c27de0cd9043f821f411021063067a81d6c0ece07cf00228206c002e01850848850fc0ee206ed06f381c12008b018d0a2a833d40ece010500698227c092e000703bf80ee40086072f04cf80114133a014308b781c120287018d0003840dc0086072f0022800e410fa069d043f822040d72074d05668373c15fe067f061d8227c28aa106303ad804140efe099f038d8050c244e032d81168343a0287018d00038267c113e04970a2a81dfc077200d300828418c0eb6071b0161840dc0086072f0022800e410fa069d043f822040d72074d05668373c15fe067f061d833d40ece13ef066c81bb411520de709d481dc406c60171071780cb40f06137f00a182fc406260e950215810a405fe034f083580e1414da134b079e82d2c11be04bb02ac83b1c1de6057105068119c09060481028bc36741b710385881b81f3c0eb6087d043f819fc0d3a0b0103a681ae4159a0881011c80d241012019300908404c20f90349811b84874164e00ff03e3839ca02870881043f821f40dda0de703b8833d4113e1063066c8223c05da02e5063c8296c1182043700a140cb60e5e077f04cf805b40236032381ee828fa0287076703bf81d6c206e07cf04cf83c140dda08a9038d80b0c19860039043e81a7410fe0881035c81d34159a0dcf057f819fc18760b01043d81e0c26fe0591047883714101203dd00a1808dc04fa0b23065e82f3c243a009b007f4050e133e075b038d80b0c206e0039043e81a7410fe0881035c81d34159a0dcf057f819fc187607cf058081dfc10f602250536808041f320b4b00f2803a41e860517007f8042404ea0b1100438025c179d004580c68515419ea076700038227c20c6075b00828034c092e077f01dc8010c0e5e103704cf83bb40e3602c301ae8050c008a0f31038240b0e0efe0323018b81bb404b301ef03e483ce20287018d00038034c1dda071b0a2a833d40ece089f083181d6c020a049703bf80ee410fa087f033f81a7416020043039781d340d720acd04cf84fbc19b2088101ac80d7407ba033100a1810ac1116042902128223c0ee2031300b880bfc05ee011b0835806dc244e0237093d406de065e088103c18376c10fe087d037684ea4078e038301bf80d8c1c460db9029d8066e199204bb0478841f402cf056f06624050e07ba071b067a81d9c113e106303ad81dfc133e0cd9063c8296c118e0c9706048291405da02e503b88046c0f06137f02c88489c01920237013e808cc010e0a31004982f3a023713a505ec4041601a6089f024b85154031a000703bf80ee40209) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd300b68136c008a07f500828227c092e145500c68001c0efe03b9002181cbc133e13ef066c81c6c2126077100b88079c0ece116103c182ecc04ea09e880f3c0634000e089f024b851540efe03b9002281fd427de010504cf8034c0e36109303b8805c402f2016d026d8232c174e0901043e821fc0cfe069d05808010c0e5e103703a681ae419b2) (ReplayFast.packedGroup 1 0x33701e7017480c7418120a47017081dc40eb6042b00bc84d34046e09e9007e803fc0f0600e500cd832c42282135700c9835aa03cf))))
def a9 : List (Nat × Nat) := [(34,0x3f41e00c905802801320790300164082038), (130,0x1fa0f006482640f20690300164082038), (141,0x7c03c010007f03c81d00e206802780dc06a030), (157,0x14c06601b00ba05b028013408800c), (161,0x3fc1e60d806b82e817209e04c825410a056), (179,0x10107e83b415a0a004e8264118085), (182,0xfd07803a01920b005782640f206002c8120082038), (205,0xddc64c2be83f41e00e907203801b00d706483001600af054828814209e04e026412408c045022010a08003c81c40d006002c814009004101c00dc0600220100048014004), (219,0xbc05002680f806002d010007903a01a008203c01c00dc06a014), (300,0x3c015808003881a00a004d02080d405a024), (353,0x7803801520a504282000d00600280134082035), (401,0x7c835c1520a004c8220030017), (406,0xb881a007003501680a404c008), (420,0xddc57d0b8830014408002d014009a04202080e8070037018008801c008), (423,0x2e20f806002d010007903a01a008203c01c00dc06a014), (424,0xdd857d0a0828813805c02a810807803a01a808804000c), (450,0x7f83e81dc0e606b831c17c09704782140fc046), (651,0xf607903b81d40e8072031814c0a2), (806,0x1b00d706783241600af050022010a048)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87f043e83c2c15160757011b8351c044a0f3d02298310c1db60cc1050c8101c0396039500a48415201130e8504268240411fe08cb04618207419b2087b043e8227c20c60cf5063c8111c0eae07630448810cc086e13b902b681f3c020a07b9001c842440dd2096900448330c06c602ff02408122c090e0e2f059184d4c20a10105867a81d8c2772089f04658111c08660c7904488418c0eae084d040e83364271e0359038b80c1c1e160088806ec267c19b200dd00b38041426f206d48082c33640906042501758354c08c210bd064b824b4268a089f051d82074133e087f043e82134020a13f1017f80bdc0aae03e1019480c9407660ee705bc8286411e2056f036384d240dee0727036f81ee40f9a109082b7c267c10f6087f025581b0c184613bd037f4120e1d0a072b036784ddc0e01016780b381dcc06a71077085c4059e113e099d040e833641102084d00828135409a21077074281cac28d60701038b81f340eee129309c98038c00820763011b824ac085a0b73025f83a7414da123104488107c11160a6105a5822dc0eae0f0b037480dd41492096108398059a020b0cd9067a842e40e560763094981c0201bb081d04cf8336410fe087d04408227c0c9a010501a981aec0d42074f034183a7c1932077303b481b540e620b0105cb81f3c0f1e10bd042281ee4020601cd0504824b4190600fd040681d7401ba00e509c683bbc03950353844f8267c0c9a035309f880bdc103a0cd9043f821f4109a0443021280bac147610bd06a98422c0aae08c1064b81184090603e104a780ca4076604df05bc8254412ae08f107ab84564095607350203833220957129309be81b320887084d043d83a140e560763036782e5c278613c1011681d5c08830a19021ec24b41a8e0bfc81a9c207419b2087b043f821f4113e133b0831842e40eae0e85033c837fc0ee6072b03b181b3c172e07cf09e1830ec0206022d050480c4c250a1091007e829b40f96088d038b83d240dd1010581a9841dc0ee6084d01a98134409aa089f04ce81934103a099f066c821fc10fa0881039581d8c0e2e13b909498413c26fe0ddb02b6804141e160a8b03ab808dc125a041f045582f741a8e0225079e811241c3a0453062183b6c086e08f1050c8101c0396038500a480c3c1b7e034d00b6c258425e1010582688220409aa06e9045480c5c12d2036306dc8330c1bb6137f043f837fc0cf20e85044f805b4087a0bf102218233c070e03890082410f60a76137f03e78213419b2087b043f821f4113e02e500a1823c42102030f01af812ec08ce02ff061d81254086e0b1105918110409550353844f826740c9a081d04cf8336426761063085c81dcc0e56075703b181c5c27720f0b01a98223c0626043d02b6c2f64046e09e8821ec0bfc0852099f03b9820742676089f083181d5c1e1606e9045480c5c1986072b032681d8c2772137f03a482b4c15760dcb066c8413c10fa087f033c81a6416020dff035a83a141102016d01ae830ec0072106b056e82ac40f1a0ae7021e810cc0ad7053f0286c14341b39043d818b8227c06ba0039017f810a41152099f040e84cec1e16096901b184dfc0f9e0cd9043d822041bb60db9029d810f4088e08c10255815ac046e105309dd4052e029601ca82b5c22a4103a0c83007e80394019600cf057183bcc15be0cc5050c815bc0396055980d48331a095707cf058882c8c22a1043d866c821ec086e043d058882c8c119e0441885283cf407090353843e8227c0c9a106303ab81d8c0dd208a9018b825a406c60e2f066184dfc2676087f052d82fc40866043701728431c190208f1025d80d4c10aa04f1062683bcc0aee056d01abc283408fe0cc681a9c1ba41152031704b480d8c1986137f043f821f411020db900b68050c1b8900d380228061c0302017b00c4820740086018d04cf84fbc19b20007043f821f411021455024b8227c04ae131d099d8418c19ea00d3046583794213210e1063c8111c1d0a06b5033c81a640e9207730395802b40eae0763086382244086601db00eb8074c0f9e077701ae80d641ec6138f019880c1c0e2e008903e482a2c1dbe106107f48042c0f560c530197c064403cf00a30050841ac03cd0089821482244118608810374825a406c6008906dc4034e263a0cf5066c842e41d0a0773039581d8c0f9e00d303808010401c60209076e4034e263a10b9044f802b4133a071703b98074c03ae01db067a81d8c20c60757039581d240d320679035a84cec103a099f066c8034c085608910445810a4111e035d018980cc405fe02f708358043c02da07c90545841841fd2010b062980644014600a100f3c01cc1f35016d8197822040dd20969066180d8c0706037f00b3c04141b71010f84f48042c18d501058374821fc10fa088103bb8376c0a760e2302c2812ec20ae016704784034e1d0a131d067a81d8c0f9e077300e98075c03b6089f083181d5c015a072b03a481a640cf206b5099d82074133e0cd903d084334088a0433021b8231c218e077709bf8034c15160edf008580574046e07ab03d68028c1b060fa30050841ac00e600e5051a82d1418a6010f08304034e0eee076303ab821fc10fa0881037480c5c19860bf106f480d7412d202e500a180e0c06fe03630640823c4211e0db90717812ec09e20c4d0506815dc1de50045802180634133e00070a2a8125c113e103703bf81cbc077200d3008280114119208cd048881c14008200e3074d81d9c02da018b00c181dc421be0355051d405b611920497044f82dcc19ea0425044780d540ee20185074a40116020a00d3044f8125c28aa018d000381dfc077200430397840dc133e13ef002281fd4118601e700b68060c0ee2109302c54079e117a07f503bf833640e0a07cd00208038c287e115903b381e0c03370e9d07df405b601a6000700228232c113e049705d38240411fe08c303fa80414031a074d056682b1415820abb06e5851540efe03b9043e821fc0cfe069d05808010c0e5e06b904cf84fbc19b207a104408066c02d9) (ReplayFast.packedGroup 2 0xf51007280e5419620cb706604059e1186087f043e822040dd20969066180d8c19820db9025d8052608ce053b024a40416109a081d066c80524063a0317038b81ba4209e010480a4c21341186081d066c821fc10fa07a104408227c05c20301017481c5c209e01050374825a4198603630660836e4097610148082c2134119608c3045e8207419b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x87f033c81a64160206b504268232c113e0ba7045e8207411020105021582244083e088f021f81d5c02ce0f0b09138424422820717011b81ebc1eca01bf01e98320c214a) (ReplayFast.packedGroup 0 0x396031200dd0044813440e920ad3055d8372c10fa))))
def a10 : List (Nat × Nat) := [(34,0xfd07803241320790300164082038), (68,0xfd07803a01b00d706a03241800b005782a414209904282000f207103401840ac0540240104070037), (105,0x1fa0f006482c01320790348164082038), (110,0xfd07803801b00d7064830016c0b0050026410a07903401840ac0540240104070018), (114,0xff07e83c01c00d806b835019c0c906002d81600af054826410a08003c81c40d006102c81580a804f024010407003701800b801c007), (135,0x30016c07f03c81040700370180098040016), (164,0x7f83cc1bc0db06c035c18c056), (165,0x2c00e004001bc0c205c028013c08e020), (179,0xff07e83981c80d806b835018c0b0057829014209904281580a802c), (182,0x3b81d60cb05f02bc14c02e), (205,0x3fc1ae0cf06482b811c08003881a00a004e01f00bc04c00e), (243,0x9b030016c08003b01a80cc06402d010808203801b80d404c02200e005802400a), (407,0x26c0c005b02000ec06a03301900c205d026810808203801b80d404c02200e005802400a), (425,0x7e83601ae0d506482a41400990428150090018), (427,0x4001fe0fa06f03701b60d7065031c15e07e), (542,0xb803f41b80cd06482141000710340140098030), (544,0x17007e833419208504001c40d006102e8140098030), (545,0x1fa0f0070035019c0c905b02a012e08504001c40d006102a0104070030), (577,0x6a030016c0ae05402140f20680308150082030), (597,0xf0067030015007903881a00c204101b80c005e024), (646,0x3fc1ec0e8073831815e0a6), (684,0x10007f83e81ec0af03f01840be04f), (693,0x3fc1d00e706b831815e0a6), (694,0x7803000fe07903881a009e04101c00dc060020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x145509f78125c113e018500c0805e402e2018302d68034c015207f5047f8240406020133026980ddc0e5e00cb016f80b4c0f0602ad82808376c1d8900cb844f816b40fea08ff048080c0402660377039780d2c0e3602fd02698135c206e06d303dc8230c10fe087d0440838240dda04eb01d98032c1122043f08d280f1c06c60cc100a6c36e40a7a046702474032e0fea08ff048080c04206e06d303dc81cbc0696071b070481bb409d602fd04168230c10fa087f033f81a741602089f02d681d340d720acd049882204268a044903b3810dc0f9e03c9044682fcc06220103013780564179e00ff0886803f4056200f101568032c029e014d06f58210c2422012780938114a079302fd04168230c0fea07a1044080b8412d210a1018480bb406c603f906dc803f40a7a01030084831a4010e03a581d280f220767093103c18164c0a02040d095683c8a06ef04d30369820b4206e0931044082a4c1af20359008181e0c01fe0593028080b641d8e09490860404ce206e06d303dc820b4120208ff046181fd40d3a087f044081ae40e9a0acd06e782bfc113e05ad033f824c410f6087d0831833d418f2044703ad848440ece08910214810dc0f9e01bb016980d640e5e02fd01a581c6c1c1206ed01e3825a421420363066080fe41b7200fd029e8119c0206015d054f8124417ae04bd009984c641a86129a81acc20b41af203078081827a206030931044f82e9c09b20c9b04488223c037602b981698227c2162072f0124840dc0572082d001c8043c13d202ff013a80c4407ba026c815cc227c26c60c4b038d80f7417660275087f820c413d101bb83c1804960b26050102988138c1d8d00a980698001c10fa087f00c6806040cfe069d05808227c092e145500218060c0b5a103703a681ae4159a017100c2824c4110213ef032681d9c024a06d30416802a405fa0055082180d2c12f20327045d80ddc116a04d7026981c6c111a02ed0376825a405a604eb089180d8c0702038701fc836e40a7a011101e280e94010e0109088680fda022302d309db402a6031a000700c0840dc0da607b9041681f3c10fa087f033f81a741602074d035c82b34030601850021824c410f608810a2a84fbc092e089f0397835e40072010300a0802ac043e0a9309f880bfc163600a90088811240856041f03ad806ec051f00ff051881f940fe20835090e8064e03260f9c810fc21ec113e0c7902238223c086e0313017f82c6a024b089f032681d9c0b5a093104ce82e9c1ac604d9064d8285c0e3604370831822441116088f03ad8233c06260e95017f83144091603dd009280b6405be02d300b4c29dc0f0501258397840dc0f9e087b00928327c071e050104bb81e0c0f720039058a82eca024b072f081b81f3c10fa087f033f81a741602087b04408049412ee07b9001c82c7c162a0f2705d9844140b2607828092c20c40e5e033101c680e3c20d6008903c18092402d100d3844f8125c28aa004300c1816b4031a000700c0840dc030a093109f78098404d2025705a68438420c60cf5063c8111c0eb6121103b38224411160429044781f3c01a607f5009281b4c105a1109065181ee40f06021f01a581c6c1c3e06ed08768286a043f1037036981ee4105a089f0397800e413d2010f054f80bfc264a03e10188404960fea121103ad82d341262089f086480494043e082d041483bd42751021f83978327c0a0207830073813ec0a12103703b381f3c169a087d043f819fc0d3a0b0103a681ae4110209e9008580574058a0153015c8048c043e07b900238075403b20a9f005382bdc0f8e0839094c4087e193e050103c181cbc206e089f09b180d741dea1307019884ea4021e016583d583b7a024b072f03fa840dc0ece07cf090881d6c113e093105a68426410fa087f033f81a741602074d035c82b3411020831010f8076c26c6035d038d80cc42206016500ae81bb4078e096900a98053c09d610a101b18330407060125025e814c40ae20db902ad806fe08ce0a0c8069c40dc0f9e089f05a6824c421c2087b04bc8233c0626072f017f83144091600d30369844240f72003900cdc03740f0500d38397840dc0f9e087d043f819fc0d3a0b01043d82204113e099d038d8034c193e038f0280825dc0f0607b900238037601ce0c648069c1cbc169a083100ed80d740662038d01c7841ac02d2008982c9801161bb6058e8021c001c031a145509f78125c133e004300228062403020187004482324119a08bf085e83a140ee6072b00698059c0e02131d09c98038c00820cf50083829940ec500d3846482334217a0773074282074133e0cd9044f82444121e00ad036781ba40f7210210704808b40e2e1227094281d5c073204428044c0114030e018100bd806240086018d04cf8001c28aa13ef024b8034c01ba08bd00448059c01ca012c80b3c207419b20e8503b981cac0e02084d09498038c22b2004103e681d8c033607768044c125c27de145500c68001c0086004500c4805ec03020187006980374119608bd04cf8227c0112012d008281dca025b08cb0461821fc10fa0881044f8109405d60de506a9841340892048102ab80c42020b084d040e8336410f60881074281cac0d9e07b90810849140206022d0641827a4044a00e9014781dda0113049709f785154031a00070021801140312017b00c08061c01a600dd0072802240ee500e584658230c10fe087d04408227c084a02eb083c837920113004504268125c27de145500c68001c0086018900bd80604030e00d3006e823fc119608bd040e8267c19b2087f043e8227c0e56008903b1810b422c20b7303bb8107c13d20757011b80894244e10510919834b40dd10089824b84fbc28aa000700c68267c008a017b00c08061c01a6004300c4803740e5600890268821341196089f05d3822f4277200e502168143c16e604bf022f810ac1122041f00968059c0eae122700f781f241fcd00e5802280604000e0e8503e784fbc0086072b006983364252613b9024b85154031a099f00bd8061c01c9) (ReplayFast.packedGroup 2 0x7b904168442c084a049701758354c08c210970498821ec110213ef044f816b40c9a0d97085e811241bea076702698004c10360011021b812040f9e0db9018a8034c0e5e03cb038d804cc2152025b0704404ce10fe087d0376822a417de036308754034e0f72111506bc4032e084a0931024b8227c09b20c9b00c58437a01530043000382204031a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcb03698442c0266011500c583aac1d5e10df017f812040e5e04cf02698034c14de0db903eb81f340f9e0b8103b3404ce031a0007081b85154008600a903b88032c0da6) (ReplayFast.packedGroup 0 0x4ce031a1455024b840dc0ee2042501758354c212e))))
def a11 : List (Nat × Nat) := [(33,0x7e83c019209903c8164082038), (34,0x2000ff07e83d81dc0e6072037817c0a2), (68,0x1fe0fd07b03c41dc0e6072037817c0a2), (84,0x1fa0c905802bc13207902c8154082038), (101,0x7e83c41ae0d506482a414009904281e40b2054), (105,0x1500860340118082037014805801c007), (110,0xb604301fc0ec04602080e006e02600b0038010007), (114,0x7e83601ae0d506482a41420990428150090018), (130,0x3c01b00d706a03401920c005b02c015e0a8047022010a08003c81c40d006102a0120082038), (136,0x3e015007f03c81d00d004101b80d4052007), (146,0xff07e83c41d00e406b83401600af04f027010a07e), (147,0xec068033418808c02d813c09804b), (150,0x3f41e00d806b83541920a8050826410a0790340150090018), (153,0xfd07883401920b0057828814009904302140f206002c8150082038), (166,0x3a81cc0e406d83601ae0c605b828812c056), (178,0x6002000a004d02080e006a02d010005c01c007), (179,0x78035c1a80c906002d815c08e04282000f20680308150082038), (180,0x10007883a01c00d005781f80e0060), (201,0x14c066016c0aa050027813408800c), (205,0x3f81c00b604301d80c004602080e006e02600b0038010007), (221,0x1fa0f107403901c00d706802c015e09e04e02140fc060), (223,0x3e81e60de06e036c1ae0ca), (271,0x4a41d00d806b83401920a004c821409002600c0038010007), (327,0x1bb8afa14c0a003301800a2040015409e04d022010808203e01c00cc060022), (342,0x10007f83f41e20e6072035c16e0af051027010a07e), (348,0xfd07883801b00d706483001520a404c825010a07f03c81d00d006002080e0040018), (387,0x12906001fc0f204101c00dc060020), (428,0x30015007f03c81a008203801b80a4040007), (443,0xfd07883a41cc0e006b83241800b005782a013c09c04281e40d006002080e006e020), (466,0x7b03cc1700b7053025806c033), (473,0x7e83c41d20e006b832416e0af05682880fc060), (484,0x3f41e20e6072035c1880c005b82d01600af05682901420990440214100074034010407003601a80b0052008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x145509f78125c113e018500c08060c206e070502d68208c0f9a00c3036981ee41502003500a681fd4117a08ff0480804041f1204d3064e8040c00de137103c18164c1bb60131039780bf40a820ec502818378c00ca10a300aec0e842039013183c18164c0da607b9038281f3410460931078c8140c2072052d0791813a41dca06ed03ad81d9c242207c9094f40406092e13ef0a2a80634000e0043001e806140302018300618053411fe08c303fa840dc0e0a06d3001a81ee40f9a0823043e821fc0cfe069d058081d340d720acd049882204113e1063067a831e40eb607670908822440262072f01a581c6c1d2206ed085080fe41a5a080900ae825d402060a09008081f1c1e35015d8376813ac12620ca3050d828a421da07828098c1b4c0f72070503e68208c026209750955801bc130e0219078c404c601c607cd04118098419460131007f40536206e07050369800d40f7208230498821ec1102089f009983e2409ae0c9d00a68222c111e00a904bc80c4c1ca2072f024484d840f06136b09b640536206e06d303dc81c14006a08230498804cc193a010302698135c1f1207cd044f816b410f6087d044084d1408920437058d80bfc27e200550193840b4174206ed047e8448c07f2014d00adc0b4c289d014d83c18164c0a820eac8099c227c19ea0c7904458223c015100c380c68001c03021037001e81c140f9a0823043e821fc0cfe069d05808227c092e145500218060c0b5a074d035c82b3402e201850498821ec110213ef026c8326c1ac61063067a822441116088f021b81d6c2422076707b18292c216207b901a181cbc1b8a00e301e981c6c015207f5009980ae40f060593062e83c64020e015b059282c740202015304068002401860f5a8099c40dc0e0a07cd041180984194611030098c0864024b0107078c402a6216a0312801ec010c000e087f043e82204031a145509f78125c113e00a9009981fd4118608ff048080ac405ba018900bd8061c0b5a0321009283e2409ae04d3018a80bf40696003d044881094087e0e85036781c5c0f720e09084e813ac234a10a101b1805341a59003d8a2a8001c05620189024b84fbc031a00430054804cc030e032103fa8230c11fe0901009283e2409ae04d3018a80d2c113e05ad016e822f41262087f043e82204268a0449021b80ab4075e003d01758354c212e046106dc8330409f6040301b480e6c072a12bb093081ee4268d003d841680b74118607f503d083a140cf20699038b81d8c0f720e09042281f3c034a109d001e82fcc0206015900e682824190600fd088682f5c0396080d0078c03c41a29003d838b81fd41d0a07b9084e80b740ec612bb00d281f3c108a0e0901ac81d240d6a082d047f8230c117a087f043e80f24214202530623808fc048603f90696803f41012010300ae8073c058a0a9f0620831a417ae01cb001e832e426860a1900988203c1d9903af845e821fc10fa0881036781b3421ee02eb06a984aec1b720461027d83304080603ad81b480e52055b04d30480823fc118607f5043d821fc10fa0881044f80ab40eee06d9097681c8405d60d53084b830240f720e090818811841bea0db906968330406d203728156c22040b2602ac818ac227c0b5a02dd0480823fc118607f50498821fc10fa0881018a8109405d60d53084b83024268a04490230812041b720cc101888157c06d203e1029b80ebc076a03ad077384c0413160a19025481024080e121306418040c039e01cb01bb806940d9a072906bc84d1a06ef087b043e822040e6a133d06bc84bb2024b089f02d680b7412620d97099d8418c19ea0c79022383a140d9e075703b18224408520437041681ee40f9e012501bb80d2c0e2e10e5070f8428407f200fd01e5c0574039e04f9054f40dde0ec601a5074281f3c0d9e02dd039580c54049200e7088484cc413590321816e8240411fe0931043d8227c09b20c9b05d38358c01ca133b067a8223c195a04370742842c40f9e072b0092845cc034a00e700a7805741906024904d6820c41f050125809281dda060304e3029840ac602660901047f8230c117a07f500548010c000e087f043e82204031a145509f78125c113e0771021280bac1aa61097060481184198202b103698442c0602018b01908133c09a6037706fa836e40e5e04fb01b48100c06960395038d840c40ca610948190c40dc0da607b903b88442c084a02eb06a9811841262087f043e8227c21f2044b019080b4c06b2072f01a581c6c1c1206ed01c6c34b417ed032183c181404080e108e8180c1b4c105a077108858425c084a02eb06a9840dc12620881044f816b410ba0d9902248134c06ee047f06dc81cbc09f60369020180e54011209750a3781e0a05630007044f804cc1186018d005481dc4181202eb0212840dc120208ff03fa8010c1262087f043e8220428aa13ef024b8136419360bf5018e80c8421f20dad00dd80464023a06ed038d81d9c05a607cf076f83ca2026700a90021824c4000e087f04408063428aa13ef024b8227c0266081d016e8062402f6018702d681934217a07630742821140f9e02b10367820b40f72030107c48135c09a60315017e80154069609790187822ec116a07170447822340d4a109d07048112411de04eb0891825a4086e03f901b1803f41b72015d00e782a7c0286053d023381ddc09220bd70670824cc127a0131022a81d5a062b06cf041683a14103a088103958408406b2010303bb8320c0b26050106ed83b8206030931085e81b3c105a0e85043d8227c18f2044708218223c086e072b0189800e405fe010f0069844240eed02b18498842f41d0a089f032681d8c0f9e084502d680b74103a087b026c8326c133a0a1705d38358c20c6089104458223c0e2e072b021b81d5c119e0313017f8122c090e02b104bb820b40f720301001c8387c16220b1b0087843cc01fa0ee90323844020603082d03958076c008e010f088040ac60ec60845044080e34071e0089064f843540eed013380548010c12620007043d822040265) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4302d68030c007a09310003821ec1102018d09f78365c19ea0c79022381dc41d0a0701065682244111604290447810dc05ba0189041184aec0f9a00a903bb823fc1202059306ed83174020206cf092182a04006a072b08a980bf40a820ec50851805741bc50101874281c040f9a082307b1842c42486072a8061c00f400860007043d82204031a) (ReplayFast.packedGroup 1 0x29b0d53084b82174104607cd03dc800d412ea04490230811fc02060437058d80044029a07f5066084dc424c6078300aec164c25910101844f8125c28aa))))
def a12 : List (Nat × Nat) := [(30,0xfd06482c015e09903c8164082038), (84,0xd806b834019c0b00570280132094046022010a018), (97,0xfd06482c013207902c8154082038), (120,0x8c03f817409604101f80e805801c0090034014004), (128,0x1fa0e806482c013207902c8120082038), (146,0xa082b80dc04101b80bc01c007), (152,0x9703f41f40f1070035c1920b005702a014408e03f01a00c004101c00dc040007), (153,0x7403601ae0d006482c015c0a004c8214090018), (166,0x1fa0f107303901c00d806b83541a00c906203001600ae0540288132094049022811008604281e40d006002c815009004101c00bc052007), (173,0xa003000fe07902080f007002f), (174,0x1fe0fd07d03d81e40f1072037814407e), (384,0x8003f41e20ee07583a01a00b0), (443,0x9403f81e20c905b02d415009904281f80d0041), (454,0x7e83b01b40bb05802bc15a09e049023011402c), (470,0x7703ac17c0bb05802bc11c02e), (485,0x2820e006702000fe061028013c09a046018008001c008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b00378022c045a020d0466822fc122609190382830e40dda07cd007681e0c003a0265081c801a4045201ef002d81d6c010602ed09d540836020e0181081b81b4c0072077f041781ee42856004b01168022c00de006300558227c092e03b900c28001c055a074105cc81c6c03060171068880b7406420705061c81e0c0b2e02d3010681bb42062001d019480c4c148e02ff03ad8396403de07c9012a828441d7202288194c21fc10fa0d11044780bb41112134507c783c7a041b02ad03a081e0c20120597038281b4c0efe082f081b821f41a22089f01f4822a417de041904e0840fc1d0603d9010682dcc097e089102148223c09be0947029f8401c149e058d0401815a4147102d383a08165c0efe082f0460824b4207202d303ad40c860da6077f0417850ac0e8202ad044f819340ece0bd903c18165c058a03fd0795835440eb60a0f0376824b42756001d018ac0bb41f1d02dd83bf820bc206e074101568227c20c60cf503ad81d9c17b2078302cb80b140e0a02090169c40fc045203e90a1b40b160e8202ad0795835440563104103764041e000e018101568061410fe0a17008380862055b0905048181d020433072308d681cba020f089f00c2826740306017100c08001c092e01cf03a082ec4020d01cf843f824bc235a105b0a26851a40e1e07450258842140e7604d9026e81d0c245a084708628046a020f089f00c2826740306017900c0821ec000e0d11024b81d04206e071b048e80f5c16e209bf074a80bfc111e088d09a28326c2102076703bf80ee4278a010703dc820bc039e04db06e882704080203fd01f481c140dda12d904b54073e268a076703e78227c1936077f048e825bc14b60433021b80d0c164603fd00c6c2f640f050107844f840d4204600bd826d8374a000f145500c68001c016a00bb005f802f401620107008c80604026202fd00ae849fc0d9e028b036240576113e09e704d0827820263089f04cb81cac0e1a02f904d040476113e0b8b06924046613f606d3093f81cba020f00070058802f4017e00b500c685154092e089f001080604030e0101021280bac1aa60a3b01888232c19f90101838b80d2c0e550043850b800f62222072a8010c1c6c0696072e8003c063428aa13ef024b8001c00860931001e823240fee0915048f803fc0042018900c3842f401860b4d026b8073a01870e85038081b3c006a07cd024b8410c0e5600e300614008627de145500c68001c0086003d007f8247c1236091503fb823241262087b081b81dc40e0a06ed036983034221607cd03dc800d412ea0021008a8062c163602ff07554008600420425043d82204092e089f085e8366408920011060f810dc264d00ff848f8246c0fee08c904988125c030a018100c181bb401fe104305a680c9a01ff0181081b824540e0a091f0369800d40f7207cd043e821fc0cfe069d05808246c0dda074d00c1805e4030a07f70464824c410f60881024b8227c0e5e00e3006182d340a4e051b064e84fc4020601410055801bc05fe0489078c8323c01a600a1021b8218c04aa0449080c803fc0856041f09b74030e0f72087b024b8227c18f20447010f8223c086e101b01898095c05fe0c64801ec010c000e087b043f821f41102018d0a2a84fbc092e003d006180404022a018b008f8061c0232011d081b81dc40e0a042501758354c104607cd02308041c0da6003504ba8040c02b2006f058d80bfc1d5607f5045e823fc1202137103c18164c190201310397815041d820ec502c4813fc0a0604c500a6c053c0ecd010780c68001c02020187081b800f40e0a07cd0a2a8030c0ee21097017581094031600430498821fc10fa088109f78125c113e04d908588032c17ea0dad0225843e40e5e07f5046181bb40ece043307848038c00820c0906dc80c740e360d85008383c6414ca04fd064f404060186003d0021824c4000e087b043f821f41102145509f78125c113e010105a68135c09a604d900a680b74031201cf047f824040432034b00ae83a14084a02eb06a98425c268a04490230810dc19820c2309a384aec25da0ec101564057609a604d9016e80574105a08c3040e82d340f7202b10448810940e02071704ba84274020602b9807e80fe41c1210a08158c134c09b202dd00ae81ee4105a081d05a68227c0b5a02b10a21823fc118604d9026982d3410fe087d04408227c0e0206f501758354c212e0c090704840c408c20df506dc834b421c60cc08158c227c1262044902698136405ba015d03dc820b405fa0901047f8230c103a0b4d02d6821ec10fe087d044080ac412ea0a8109228040c190600fd007780ae405d60d53084b8302408c2047f06fa83304078a03e7049280ab40e420e0901b9840c2057302dd040e81c5c0eee0e09084e8033c0b260541027580dcc171e101c8158c227c0b5a0931044081c040e161097042e8164c1bb60541096440576113e05ad0498821fc10fa0881036781b0c21ee042501758354c10ba134502248118408fe06cd021b833042576126300ae81b62043301cf0480823fc11860931043f821f4113e0219074283b3c084a02eb06a983024105a044902308120419820c2309a480c4426fa032901f040866039e08c3040e8227c0b5a0931043f821f411020219041681ee40906101b021280bac1aa61097042e830240206015909a28112408c204810641810dc19820311093180f840a6e03250773812a4242602b101ac8439a0563047f015881bdc0e1600e902c9816220563082d040e8491401de12b50156c378c211d0253837e81f240db50219844f816b41262087f043e822040d9e06c70361843dc084a02eb06a98217401c60041041181f341b72134502248118408fe0edd036683304042e04fd0931831cc0db101cf816e820741262089f085e83a140e0206cf041181ee412ea0483008180d2c01fa071700648033c2246109c80a6c010c020204d9026982d34113e04970a2a816b40186003d04988001c10f6087f043e82204031a13ef081b81dc40e0a06d3021280bac0299) (ReplayFast.packedGroup 3 0x7026f0055805640116021f026b8134c041a0783012482ecc25ba02290376840c4003a00c701898291c05fe075b09088353401420d0708fe80a9401f202a7020c805441f1e0121000182cfa018f001d05cb8022c007207b9043d821fc10fa0d11044f8223c05da02e5022483e3c140a0c3f021b8031c01b20809058d800241bd5022982ce82484126211128106c16741242087f043e8344407fa137f06a88140414420e99025d82ecc011202d1084f401a612621037036981ee4169a0a1b067a81bb40ece0d0b03e78087a00b7018100c28125c113e0007015681d041732071b081b8041c0da6003903dc8060c02e2077f0a1580ee4105e))
def a13 : List (Nat × Nat) := [(1,0xddc57d09484001fa0f107303801b00d706803381920c105b02d01600af054028814009904402140f207403401800aa04f024010808003801b80d406002901300880300120070028010007), (3,0x1fa0c904c81e40b2041), (16,0xe006b832413208503000d8068018), (30,0xc905c02d8140099042815006c018), (33,0x1ae0c905c02a4140099042815006c018), (45,0xfd07803801ae0c905b026410a07902c8154070037), (52,0x4001fa0f107003601ae0c9054028013208503c81a40c004801c00d404c018), (94,0x3f81e00e906483041520680300140090040), (97,0x1d00d706a03401920ae054028013208503c81640a804802080e0060018), (127,0xf1070035c1920c0058826410a07902c8154082038), (128,0xd706a032413208502a00d8068018), (131,0x1fa0d706482a413208503c81640aa038), (140,0xe006b832413208403000d8050018), (142,0xd706482e01520a004c821006c018), (152,0x1ae0c905c02d813208402a00d8068018), (166,0x14e07003380dc06002f014008c00e), (174,0xc905c026412c0860420150068018), (198,0x2e00fe07803800f2071034018009e030), (231,0x7e83841b00d706482d015209904281e40e8060024010006e018), (268,0xfd06482d81520990490180080036), (276,0x1fa0f1064830415e0ad05002140e0040), (297,0xcc05702b005c00d), (342,0x5082640c0040), (344,0x4b01fa0e006082f4158071030013406a029), (348,0x14007e83c41800ad0540290118080034010407003501800a4040008), (354,0x12c07f83f41c00b005782640e2060026810006a029), (394,0x4d01fa0c105e826412a08503a00e006a024), (404,0x4d02000fd06b83401920c105802b814009904a82140e804802000e006a024)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2dd038083c841042006f003281ba419be0add055881e3415ce032101ff83c1c1da10321874281d8c0f9e0845043e821fc0cf20699058081b3c0f720903081682f741b2607570453832cc1d2102dd82ce8248412060d5109bf8140405a703eb076340a9e12060931085e83a140ec607cf042281b3c007207b9044f82e640e2e059d049083444105e0b9700ac8018c00de021f013084ab4083201a5010180fa407da0d7d037483984275a07568130c0ff408020a6503804082e025a0255044f8240c1732020b039581b1c0e1a0731021280bac1daa0ea7085e820bc268a0d53064b842fc119a072902308009c2692100903dc81cd4182e00488105c04b404aa0903043d821fc10fa0d11044f8082c1d0a0ecf074f8109405d60ed5085c828ec1d4e0eab085e821341aa60c9701ec842fc05fe08c1046681184129e04df08048254412ae12ed0124830c41eae0c228105c04b404aa089f048182e6404c210bd036781c5c0ee607b9001c82134105e004b01168088c044a0b4b010582dcc1122041f03ab83964054b0ed703744082e0d9e077304178240c0ec6060309698082c0eee070102cb8403204c3012d012a8227c12060b99068881fe4118208c70466824ac125a0261085c828ec1d4e0eab060480f64217e02ff04a78402409be095104ab80a940f720039016980a9c0e2a076d081880924277d02d383c38092417da0f57038340a9e105e12d3002583d5c045a0c57038540a960db206cd036a80694049212db0132c3d5c0d850261836781c5c0ee6076303ab81ee4105e12d3072c8180c0e0206e906b681dda04ab089f048182e641f120cf5085c81d8c1d0a06cf039581c5c015a07cf03dc800e41262059d010f8286c204d012d843f821f40f420d11044f835140d92073d03dc8109405d6109709a28354c0e760461042281f3c04aa07f5046182324119608ff06f28330405c2044907c48253c086604810096837d41b7203110624809840696070f0818834b406ce03730413829ec141207c90759409860f420d45036481ee40e4603e1001c84d04247a0d9b041383a4c0e710255839e80bac084a07a106a28227c21720a3b085e83abc1f1205570498824b4192e072301f081d0c1d7607390192808b4041b12270370403960022018f00c38062400060007024b8227c01b6073d07428240c123a03d709ce83a54061e004305b88223c111a02ff064d84d1421020773026681d8c278a00e503bb806940492011588fe8080c132100e583b981cf41206091d01eb82dc4113e05970811835c4080212d103804036e01ca03528008c000c10fe087d00038125c055a001104978416c28d204af0258812d4096e00db039e83a140eee076308d68167c144207cf0797813240f7204a5061f81c04006a0107060781caa020f021704108092417d600f501308492201b70497042e8062c21150011800380ab40006087b024b8227c0e82103703b884e5c084a02eb076a81cbc1aa60461006581b4c0f720039006d8062c0022134503b381f3c020e0931089d839f40b3a0449038d8404422350107881b84d140ece07cf0369800e40f7207410156821ec10fe087d044f81dfc2856082f0615808b416360c57021b81e0c0892059704e582304119a0ed105ef4036e206e0003006581b4c0f72077102128125c05d60d5302308001c0e821397039783b54055a087f043e8227c1d4e0eab0510842fc05fe00db0498824842276059d0804830fc0f060d3303824036e0ee20007015683aac05fe0741044f8125c147603d905cc81c6c206e139703978032c0da6003903dc821ec0efe142b01dc820bc1882006301168036c022a0b1b03e681f3c0e0a0767088b833a40f060b6d05204036e0ee20741015683a9c217e10bd06e982334201100cb83b881094092e02eb06a981184000e0741076a80ab410fe087d044f8247407ae00cb06d883a5414ea077f02408062c077210cd052d801ae09b60dcc8001c21fc10fa07a1000383444092e089f00c280604030602ad00838000c16c2034b04bc8351420fe0741036481d140e1e088f017281ee4125e134502228112428d2073b07c4810cc086e0485023d812bc096a04b703e7823c400d6059b0269843c4242e04c90931829ec0e72057500ac8210c17ca014f037c814240406129c8035c1cec0e860cdb0a414000e020e000700c080ab40306017900c2821fc10fa0497000181c8c0e5e06c702cf83d3418b60d730497813241abe0a1d039a81c9c094a0729025a8421400d208430478828841f12055706e884c3426920c3f04908209c203607cf037b8106400de003504e7825ea00070107000380604055a018300c2821fc10fa07a106888125c113e000304978416c28d204af0258812d4210a0f8900348155c00d6059b068e8485c099208f102538036c14420921061f840b41b26088b04448300a01b70d11044f816b409a6126302ab83e240f420d45036481d140e7613f101f081ce421e207b9001c8092405fe048701f28210c104e004b05f681124028200ab037c810ac11160b5700508028c122a0bfb046782d2c0812039d063b8262a00d7005b06e9835cc0b290069824b806140306147304978227c137e108909794016e1a8a0745039d81d0c19b613af075d4000e020e000700c080ab40306017100c2821ec1a220497044f81d04206e06d305cc81ee40072071b002d824c41242059d00348000c0e0a0133041081f3412ea01410031801bc011600650376840c4003a032901898291c05fe0b1b021b811240856088b0054801ac1a660783071e840ca018f04ff0772401ae0eb606ed081b81c140f9a059d001c80ee40a420a67073082fec0f0603ed006d8067425cd006582ce824841262087b043e80fa409d608a905f78106401ee0ba10032801ac16e605070448814b42142064f01bd4000e0da6074101568000c105e0827011481bb200071037044f81d04124202ad032681d9c0f9e06d3001c82e640e36059d0034816b4126207b9043e821fc0cfe069d058081d340d720acd06888000c172d) (ReplayFast.packedGroup 2 0x7b01f4846d200cb09030498842f41d0a076303e781b3c0f72089f05cc81c5c0e5605ad02ce824841a2202a7085d840ac09a610c1084f8252400ca02dd097481c0205bb09210481821fc10fa0d1106a880ff426fe05010510812ec0111006584818248420120e8503b181f3c0e920ad3055d8372c0d9e072b001c81ee40d6a059d049883444113e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x777012483a140ec607cf0367800e40f72089f05cc81c5c0b3a0921012a820bc04060b97015f809bc0156015900318087c056a0d7d026b847f4275a00a305d98106400fe) (ReplayFast.packedGroup 0 0x2a78498842f40e56))))
def a14 : List (Nat × Nat) := [(1,0xfd06b832413208503c81640aa038), (8,0xfd06b832413208503c81800b2038), (45,0x7f03f41e00ce06002a00f206802000e006e004), (50,0x3fc1fa0f106c035c19c0c906082d815009904281a00c20540240100070018), (52,0x3841be0d706482e013208503c81640aa040), (53,0x3f81e00e906482c01520680300140090040), (99,0xff07e83e81e20ed06b833c14407e), (101,0x3f41c00d706482a413208503c81800b2054), (109,0x3f41b00d706a83241520990428150090018), (114,0xfd06b832415209904281e40b2038), (131,0x3f815c0a803f81e40bc05902780e006e02f014809801c008), (138,0x1fc0c105f82d810007f03b01c40bc04f01c00dc04c016), (150,0x7e83601ae0c906002a013208504001e40c20540240100070018), (261,0xfd07803601ae0c905b02a013208504001e40c20540240100070018), (262,0x170078030015808003881a009a040), (298,0x3f41b00d7064830416c0a804c82140f206902a0120070018), (304,0x12e07f83501820bf038815009e026), (306,0x7702ec1600a8053023805c028), (338,0x7e83b01a80c105202140a802c), (339,0x3f81fa0f106c035c19c0c906082d81500a004c821410007903881780a80500240100070018), (361,0x10007f83f41dc0ea072035c1820bd057827810a07e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf3b026e848bc1f220fa107b6811141136043b039d81ce40b2a0fdf01898080c0f8a0fcf08e280bc4122e06f905e280d7422be00fb06a0845da00030007000183cec13a20497044f810d405f2000d00bd80604030e018f039e8481c0e7207c5003281b2401b6000100608483c1342070e8000c2744086a073d090381e8c11960f7307ef8227c1e76073903e2801940d9211f9045e84764120a0901047f81fd40f760849017c819cc0d2a0671034982c040e6e06b1068880714184a028b065d80d040df2070f00258008c039a0a09058481f540fa202f1000081cec06220adf01e082b8c1a920ae70261812e40f1a01cb0558806441d9501c5839e8274411960f73021181a540ce60d1106f2822f423b20957044f83cec086a1207039c81f1400ca06c908fc806f409be07a307ef81eec109202f903918317c07ea0745012484704035601c501888268405e2070f001182c24009901c5846181b240f76073d034a819cc1a22030901f0807140096004d0413849ac045303f10370407160a6e090503fa809bc039a026d00e580a4414320e03023b837d408c20cc1093182ffa037b02f9044f806f201b70007000183cec092e09d10006805ec030e018f00c081cf4086a1207039c81f1400ca06c903dd821240f46089f096f8395424d2070f0178805d4004600b9061281be410420983011682c24231e0f7309a2824c40e7609e303a1402e625be089f05c580be407c213f102a683e2a00cb0435090381ce4109202f9044f849fc16ca0d63039181be40e8608250032822f411960f7308a78455c0622046f08fd827e40926024f03a2806ac24750065844f810d41ac60743017c82d940df20825093f81c8c240e0739042481e8c0e6e06b105c583954082601a301ee81cec1fbe046f07f4847ec13f2049306ab8093c0a92074500d4848ec10b611c500eb8074c1795000d80038000c1e7609d1024b8227c055a107f03a082e2c25be0e5503a2824bc0e1e146907ed802e4096204b7026481cec0b42059b03a185174108e000d03648336c284d000d83a1841fc0e8a02f9021a81a5424fe0b65010c81be400170249096d4000e00060065006d8002c0312017f09f54002e038a00db0481801940006087b043f821f4000e0d11024b8227c173201130006805ec030e018f09ce81a6c0cfa076f038c81b440e5a0425017583b541476031309ee80f6415fe0afb061d800e400161059047c808a41b2a04490a2483e2412aa043105378098c22520b1b03e6809ae194a07028131c1b440ef6104d0417822ac1152025f85cb81d640dd6025581168489a045306d103fc823341262092b04968325c0ef6076503ac8009c03b6082f0969801241cb20703011681bac224e03e906a881df20227090301ed844440d9e00b7038b4003601b60497044f8240c173201c50001821ec10fe087d000383444022604250175828ec1d5e0f53018980f64206e071b039781b4c0ef2111900068402c007207b900be84514192a08fb0105836541f1202290490816741b260bef020c81f2c0dda03ed000e829ec1b460b1b05a582db4221d0229844f83654084a044904aa83e241ea60779081b8446410f6103b036981cbc1daa104d08ea82e7c11560b6d0417825140eb60b970a288386c1096022d016d84b7405a20f3f07464082e0da607b9001c824c4125613a30a1581d9c105e109a8089c036c092e089f048182e64038a00650001821ec0ede0e85036781c5c27c6017d03dc824bc0b3e0d730a23828740eae077708928223c11120445022483e2412aa011306d9833a408ae07010627820841242091903b981ba4109602d1010284362038b00db04818000c10fe0007024b8227c07ae01c5051d8062402fe11ad03bc4071601b600650001821fc000e076f00bd846b427c500db80328000c000e073d039f805fc02f6112d03a0401960006087b043f821f4000e0497044f806140302017900c180ab40e7e07790497846b40b3e0f530a2581324143a077d024d81294003203cd0503826fc1822041a800cc21f40da2067d034d821fc27ba0aff061d821ec15f6089f05cc81c64016e092f039684ec40626088f044485124088a0449067483e2408ae07030627820840f9a0beb049080046040a077a8001c001c092e089f00018006400220065006d8073c1206139d05cc80712039f06c9039e8483c016602eb038784c5c0e4500db80328061c00220003000c8001c092e089f01ef8036c137e073d017e8240c1732072b005781c5a00cb0011000180064000e0497044f80ab400ca00cb05cc82d9c038b03db0034800f201970741036481cf401820f4e8032c001c055a001100018006410fe00cb01ef846b42285001180018097c00320007024b8227c0302018301568004400ca0b9905b38055600d2012d836380396016e070c8034c02bc016606c48032c125c000e0003000c8097c03020183000880ab404d6026303a081b24125e112f0060801a2002302ad043f8227c133a0a17010c802bc039e071a8001c001c092e089f0001800440312018700c780394025a090309ce82e6404aa020b0498824840b3a10bd074281b3c0e56071703dc800e400ca0b730326810ac1122041f04458223c0e0213c703ab80c4c104207cd04ba821241d2202ff00a0807141a660b5705fd839fc0eed006580728000c0022018700c48125c000e018f00968240c273a020b0498842f40d9e072b0742800e40f72025503b1821140f9e006503bb80694054e02dd026b80554020e070080aac1cac0eee024903b1806941d0a07cf042281d2415a60abb06e5821f410fe0679034c82c040d9e003903dc8227c12060b99038b81ad40b3a0921049883444045206e908138209c19fe02bf0137802ac02b20bb3011f8090c001211fd007c803cc083203e301f582b7415be0ab103c682b9c15c602f707438294a001307cf015a80adc014200a701078084c107207b500048316402a902dd8481824c4217a06cf039583a14007207b9044f82e640e2e092100998087c045210268153c240c054d) (ReplayFast.packedGroup 2 0x90f037c848ec16fe07230116825e416d60983017981c3a003f06c903dd8336c0e861415000f81ce41cea0049011683ada001b089f04e881d0c01f60741049783c5c0b3205a1089981d14055a0695060580864018201db0006403ee108e084b039d81ce401b7042f05b1403061b9a12db04d2400361a42070f04e8845e4113e0fed03a281d0c0f46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x497044f800040e7e017700bd805e402fa02ad03a081cf421d2092f089983c5c093a074303a2816840b3204cb00d9803ec001a06c9066d849a403b60dcd04628007c0dc2) (ReplayFast.packedGroup 0 0x1b0dcd025881ce40df207f702a581cea00030007000183cec13a2))))
def a15 : List (Nat × Nat) := [(0,0x3f41920c004c81e40b2018), (1,0x1fa0c904c82140f2059), (4,0xbf053826c0fe06702d810007f03b01c80c805e028013c08403e01c00dc04c02200e0048014007), (5,0x3f81e008003f81e40e206802f014006e02f), (6,0x3f81f00f0070837c1ae0cc06002b810007103401800a00480200080010005), (8,0x1e00d603f81bc0ac02f), (12,0x1c20df06d03601ac0c906082d81500a004e026410a07f03c8158090018), (50,0x6c035c1aa0c906002a413208704001e40c2056024010003000c), (52,0xb405401e4072037), (92,0x3601ae0d5064830016c0a8050026410e07902b0120070018), (101,0x1800a804c82140f206002a0100072018), (109,0x6c035419e0cd064822010e048), (114,0x16c0b403c80e406c029), (125,0x1b00d506483001100870388144090040), (137,0x1920c105a02a013208503c8150072018), (150,0x16c0b405401e4072036), (170,0xb605a02a00f2039), (222,0x7c83a41b00d706a832418a09904381e40ac018), (231,0x35c1920c0054026410a07902a0100072018), (261,0x7003441920a804301e40c004601c00dc02c007), (276,0x1fa0c005e82d408002c), (298,0x4a41e008003881a009a02d), (303,0x1e00d606602b015008003881a00ac03801b80c0052007), (305,0xf807803601ac0d5068032415009904282000d005602400e006e007), (309,0x3c41ac0cf05f02980ac02e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a50101847f4136e008d815a81edc248d007984ff8165c08020d710500801041d35006f84cb82784015e091d05b88063c04ae04dd01ad82d4400de0b5500d28045200df091d06888165c13820d7101f483902000b0903044f838ec1a22076f07878279c0cf60b8b072a810d425be03d701ed81c5c0d9e0023000283f640f7603eb0479801bc1262092107b9850042416126706c981084278e119b07ae401be1206089f05c580f5c0d9e12df038b80f6407b602f9021a802b40ee6084d04178260c045a0225003784f24061608bf08ec401be0ee6082f0466824ac0ec60c57010481ddc1aa207008006c000412060003000383444092e089f0006803dc1ea612d7036981a0413f60f0d038d8476c0f7600b7001181cbc011a077900bb805e402fa011f00d9801e41242059d08f58055c23ca02bf01378056400c6006f0a0c847dc07b208cf014881e0c177e02a7090081bb4099e04d3041380adc09d2041d05b1812a40a5a089b021d810bc1bc211ff018981d9c07da02f100d8828141612025b07e980b1414e2095d016ac0aec05a3055d06dc40b1610860a87074540ade255e127307b780b9c23dd02a787a981e0c0b3a092104fd81b4c12060d1101f4813ac240604190295814b423fa04cf02698256c23fe0db907358157423ce0c368148c3d4c1a220f0d08f581674124212d7038d827ec0d020903044f83e041fea120507f8848040dda04d30860814cc038a0ff305d5407161c2a0e1680abc3d4c1a220f0d08f581674036609fb008f81b4c25ae071b0011802dc0f760903044f820bc1306141f015f809bc02b200630045847dc07b2017300e281d6c273204e905b1812a414e2089b021d810bc0626076701788211c04320783096e806c40406026d015d8055c0cba0fd2810cc12a409d2059d07c083df4039b0fd307c740716113e092104818233c1ea60d110786847ac0b3a09fb08ed81a041c7601c5096e809b40a7201cd090083ff40432052101f683a3a0433119d0715849cc0af101cd87a981e0c124208cf02ce81a0407d208ad090181064138e11fd04ee81d9c085e0f91028e81162038b092107a9827ec1206089f07c08480c24020ffd029080fb428210173816a82eaa00f3000300008003401ee01b3024b8001c1ea609fb068883c34023e008d03bc805f402f20177036984b5c0e360023005b81eec0d020903044f838ec23aa082f04c180564283203d9003c81d6c27320f6d05b1812a4173e089d021d810bc112e0945029a8252c0ece11d1023c811441c3a0a71042381bb4118a094106e98352c20120dbd02cb815fc11e20173078082894022f09ab0382401e61ea609fb0369834441e1a12d7038d8008c023e07bb0481802dc036611d504178260c283203d901168018c113e07c50425847dc1ba60597003c82d8c23a2042f0376807140ecd007987a9827ec0da60d11078684b5c0e360023008f81eec120600b700d984754105e09830a0c80f6410960dd302cb81f1423ee006300558227c23b60117018980bec113602f502248111c084e042305848137c128e0079046282464082a06ed04fb8352c1c95007982cb81b4c105e072f048180b140e0a00330a208028c08020079020c80fa41ff9011781ec8475410960dd302cb834441ea60f0d03e281b4c016e082f04c1808b400c6002303dd827ec1206089f018180b9c05e20fbb058481d9c021a044505cf8252c022e091903768071603de11de808bc212c120608cf016284abc0e0a0117072d406ce1ea609fb03698240c2856092102ce8478a023f0f53036984b5c0e3600b703fc823341262092b049684e8c27d2076703ad820bc1306006301168315c0f0602c507f781c14022f02d5073340236000200f707a98227c092e000304fd8476c0e5e000d03698001c1a220f0d096b81c6c004600b703dd8240c18fa02f100468045c023e01b3053f847940efd01b388cb82c240eb607cb03e18060e1ec204f303764023601ee000104818227c00060f5304fd831f405e202f9021a8125c23b6072f000681b4c000e0d11078684b5c0e360023005b81eec0f46008d090381d6c0f8a018302248109c1612004d067c8317c14a2070480c1c3d4c13f60435090381d6c1206089f05c580f6425ae071b068883c340d0206d303fc82304119a0931049584e8c23b20dcd03b3820bc20120ed107098260c1c5e006304a380b141ee100f780008240c00060497007b84f8c27ca092f02cf805e402fa143909cf403de0002090300018125c113e00f700c181dc413ce092f02cf8132425be02f907ee81c5a01ef049700008227c16ce000d0481838ec00060007068880234036609310490839f40b3a09bd06db82e2c1caa043507b383dcc07b613d90269849c40da60f0d03b881cbc0e360a8903dd82a8c11ba08d901f5823cc083212b106c981c140fae08b307ae82084006600f703b3801bc08220a650740406ce011a000d00008240c0006000706888125c113e01b305c584b7c1caa043501ed84f640da60f0d03b881dfc0e36082f03dd8260c1546002301f583fdc0eb6092d0185850041f1a11d903e1822fc170901b38046800041206000300038125c113e09fb04f3824bc20b6059f06b984f6428d2017906af81654090e0dd10060c0f64061d008d80068000412060497044f838ec00060f890046824c41ece12f68046c0004000613d70a15824bc28b9000d80008240c092e089f071d8000c000e0d1108d68247407ae09fb078680c34061e0b6b05b882e2c11360893010c84f8c0ef212d7017380bc402ee017d038d8481c1ac600af03ad8475427d2084b00068008c0182092b03b38007c04b602db020b80fa407da0f8f0376802341cc100c186b1824741a3608cf06e9846c4255d001f84178007c0f0611fd09ef4007e07fa0401096881c12001b0d110786827ec123a089f07e883d640179000180018001c092e089f04e883cec0002018900c580054002e017f00c281d040e7e073d0874824bc20b60f17021a80be40e86145d0a34816840b3212070943803ec0019) (ReplayFast.packedGroup 3 0x25f0bd305c08047e237a0db8807bc2134044a09af013e806ac17a6125d022e401e60f8a084d00d28080c135e02b503f581fbc059602cd0581846fc0395006f8003800041206091d01eb82dc4113e04970187823e400060b4f0006805ec0302018700c784e74000a030d017384b5c1c760d1107f0827fc1c8e09e10495824b413fa09e5003c8076c00dd007984fe8265c015e09ff042682dc41a2200790236803dc16aa024900d28080c23fa09af015a81fbc0fbe02c9016580b34022b01cb00a8804bc1afd00f784ff8165c13820d7101f4828041d4a0e67011784f2a00f309fd04ff82134132e07cf003c82d540492))
def a16 : List (Nat × Nat) := [(0,0x1fa0c906002640f2059), (2,0x7e83601a80c906082d813208404001e40c205602a0120080018), (6,0x3f419209903c81800b2018), (15,0x3c01c00c105f82d810007603881a00c0057028013c06e029), (55,0xfd078032415209904301e40b2018), (60,0x7f03c01c008404001fc0ec071034018409e04d01f0090028005), (70,0xfe05b02000fe076037017808e03e01c00dc02c007), (96,0x7c83601820a004c8258110018), (123,0x7f03f41f00f407803b01cc0e406e034019e0c605e028813c09c049023811408003f81e40ec07103701a00c204e01f00dc06a030), (138,0x1700b005381e00e006702000e206e03401840bc050027813404000e), (139,0xff07703801820b005302380c002e), (143,0xfd07603a81cc0e406e03541780a204f027010e07c), (151,0xbc03f41f00ec07303901b80d5068033c18c0bc05802bc14c0a204f027011c08704001fc0f206802700dc06a02e), (185,0x17807c01f40f207603881a006a029), (193,0xfd070035419a0c9046018009802c), (226,0x10007f83f41f40f407883901aa0b0056028811a08a04201f00e000c), (230,0x13408003f41f40ec06e030417a07901c00d4048014), (268,0x9a03fc1fa0f106c035419a0c9060828011008703e01e409004001c00d4048014), (347,0x10007e83c41cc0e406c03541a00cc05802b0144099046822810e08403e01c00a800c), (354,0x29c12c06702b00dc05e027813408c04501e00d405a029), (360,0x3f41f60ea073039014407b), (362,0x17e07f03f41f60ea073039014408003f81d80dc05e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c1068884b5c01ee07a304818227c105e0027038c81a3c0d5a0711033681c540e1a0b8b08ec803cc00d203d9062f81c840492096d010180694059a027d011680aec04da004f0025821bc051a0539042f81eec1672099a8013c20bc118e01570496824ac125e08cd046081fe41a2212d7007b8220c1206089f071d802dc02ee0027034d819f40eca13dd03be82bfc27ea096c8013c02dc105e0157096b803dc0f46088304818227c1c7611d9001381a440cde0725035781ca40e4e073508c3825b4040601a50166808ec047a022d06208260c0fb607e90a0e8289c07a201510670820141722012100cb8091c146e09af003fc20dc0575002784818227c25ae00f705c580f6418fa02f1017c810d4016e082f062f8009c00460d5d01168089404460b4b003f81d540eda141505bf81b9c0dfe03e9019d8018406e1007f83dd820bc040612d3038581d840f8a1415058481bcc021a03e9052d80dc4129e0bc88013c02dc105e07a307088397c04920179033b81d1c0d2e06b305978009c04fa02350116809b4009e007f00538028c01f20fa48013c1d1c1cbe00b7041781e8c244e0a4101128290c0dce0b4b00f2807fc07d20ea309e980dc400e6023f00458009c010901798124802dc105e01a501018046c12da09af011a808ec045a00f909c88013c1882007f03ed8028c07a2015103fd83e94107a07c10597405de105e08c700ab824b4125608cd04418240c113e0e3b007981a6c0cfa076503ac81cb427ba0aff057e830ec282a12d30375835b40e05015784818393201e70903044f838ec18fa04350173805da015f002d049681804125e061b049582334118e08c103158125c000e0d11000180004001a017b00c784e7403020187000284b5c00a600f704418173c0bc205e50321817ec0c16060f09c18240c113e0e3b02e1817bc1aca06110133809a404ae025d07c48076c247e0f8709f38179c0c6a063103168187c1f16073103b481d740f8a07bb0011831f4086a02f908ec8355c0b8a02e70178817e414b605c1062f83dc402ee05bb0213811bc0b9206410a1481524178205f3058482c34160e0b030304806941292096704b2801441a160f8f05f3818541c5e05dd031c81fbc0baa06ef02f4830840bb205ff067080e0c06fe036500ca8189c0bda05d1031d816d2005b092d0300824ac0c0a092f030d82334118e08c103fc818ac092e000706888000c0002000d00bd8063c273a018100c38001425ae0053007b8220c0b9e05e102f28190c0bf6060b030784e0c1206089f071d8170c0bde0d65030881b440d120667036281b1c0daa0f11036681b2c18fa0b8b021a80be423b20b01005780b9c05e203d902fc8170416a605e702dd818d40b920157030e805dc0c8206d901248069404060631030a84b6c0c4a05d9036180cec005a082b02ea81b0407d205e900308171c2396137304b480dc41afe0df901b180dfc06ca04f10166809f40bba0db90735838bc0bda05d1015d82ef408c6055d0317817fc0c760609031c816ca00c30e4304a28253c17520f8a8016c1b44086a06c7036c80924178206d503fc824ac0d9a01a5096d818c4040605c90362802bc0bce092d036583c440f8a06670344824bc119a08c703d18190c270605c304b68046c135e02cd011c808d40476023d029c8090423fa00f9007980aec02f2006103d4800b400fe11cb0051826e41f4a019700c8825fa00c305ed031d818bc045e06c302ec824ac0d9a06d5036c8080c0c4a06150320818740c6a05bb02e081b44086a05f9049681b2c1e2207c5036381b140d4e06010302824bc0c3608cd0463823040c56088302e7817840bca05fb03058183c1aca061102e282c3c021a05f5052d82dec17920dd50263825141286094f04a5817fc11c60ba905c68472c1bf2048f01ca8177408ca046b0303801840bae06c1089f830740b5600d9031c82b7c050a0d8e8030c1a9c119a08c701f480d940af60371003080a1401b20e3480bcc1b34034a06a703ed81fa402a20ce100908065c1c690177817c8233411820883048183b4420120e1304fc8250411e1015780018125c000e0d1100008003402f6018f09ce80604030e0005096b8014c01ee08c103688476416a605c904818227c171603d9031a831f405e205bb036381b14015e05e7017c81704086a05f9049681b2c1e2207c5049581b340daa06010302824bc0c3608cd046381fe40c56088302e7817840bca064302fd8182c0c1e138302e1817bc1aca0611012b809741f1201d700e9843340c62062d030f83e2c084e04230237847340be60e430304827e40926034702e38472c0c8206d902a4806a40406085b04a48259412ce06150312838bc0c7205dd02ff8055c104a082b02ec817540d8203e904b4817a406ca037f02e8817b40b710157836c81b2c0daa11cf061e80654249d00f784818227c1c76099706db83eac13c20a03007b804be1262092104de403de114a099904ff8213403b6082f0059808b4044a006f04de8244c1025006f8466824ac00de09fc8059c2664105e01db003cc02cc172e13cc8037c4f3c13fd0053824b8001c000600010006805ec0302018700c784e74000a090306888227c123a03d70029824c409b20ffb07234014e092e0007000180004001a017b00c08061c031e139d00028240c113e03d7018680bc405ce091d05b880c3c25ae0e3b00378220c1716089b044981a6c0cfa072d038c84f740ef612070057846cc15fe084d03ac82bf40f8a00f703dd8076c105e0023003c81d941256044907bb8109c00a60b7707bc8089414ae05150622401e60ef601db042681cb4025e077d0915847f400f1012f83bd8165c08020d71096881c0a01ef0903044f80f5c1716030f044d8481c0eb2067d044181a6c1c76030d017384f7415fe0afd03e284b5c0e3211b303bd81cb411260899048e82dc411f202f1068883f4413e20e6301af8137409b604d503be848ac005a0e3108fe80fa400f2076508ee824ac040e044906c98109c08e6047501b7803dc0fd608250582804bc0e05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xba9057c817fc11c6080502f68123c1bf20adb0232811ac0bba0dc7030382adc157a004f01078084c15ea0ac70042c41c410020ad68027c18bc0c760615031880afc0b7607870320832640f1e074f035d818ac0c86138306b2818940576008502eb81bbc227e05ab0027818e2010b03e901b8815ec009f028506f5803641032019705954009e1256) (ReplayFast.packedGroup 0 0x9f11c10030825141286094b06ea8131c14ae))))
def a17 : List (Nat × Nat) := [(19,0xfd07803601aa0d1064830416c0a804c821010007903881a00c20560240100052018), (22,0xfd078034419209903c8164050018), (39,0x30f95f43f01e80f007603ac1d40e707303901c60e207003701b60da06b83501a60d2066032c12907f03f41f00f407803a41cc0e507003681b00d706a83381980c9063030416c0b405802bc1500a2050027013209604a824811808a043821010007f03e01e40ec07203801840bc056027813409004201d00dc06a02200c0050018005), (41,0x3f41920a904c81e40b2018), (55,0xb803c01a20c9060824810c08404001a00a0030), (60,0x4a015009204302100f206801b80d4060029), (63,0x17e07f02000fe076037017807e03b), (66,0x3761b0cafa0da0510108074022), (87,0xfd078034419209903c81a40b2018), (89,0x128054024810c08403c81c406e035), (121,0xff07e83601ae0d506883241820990438158080018), (123,0x3601920c105b02d01500a204c821810808003c81840ac018), (151,0x1e20c90608280116088), (171,0x1fa0d5060827413208c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43904ea80c3c062608cf04228069407b202e708e284f740e060aff061d80434240212af07378134c09d204a9015f809bc0a5a026d08ff813ec05aa0fd28086c167412420931068880fa409d60c7b061f814ac09a6043f0a014018e000a004d091581df425ae072d003481c6412420d11007b8240c0b3a002b08f1824c41106089f071d82134105e0063090381124088e075902138108c099e051d007c80c4c169e0899044980bd4119e11f100558237407d608ad020c81bac23fa01ef08d7803cc0406020503b282714072e0b81032880db201e702b50166808aa0157072d033e81a6c110613dd095782bfc18760d330a0481c0a00c7082f0426848ac0efa12d7038c81cb40cfa069b0490824c411060903044f838ec113a089b021d810bc112e09d501898233c034a0203017380bc40f9611c509ee81c0c15fe0afd061d8008c1aba0b09015f8109c056a044508fe814740725001d8006805ec0002049700038000c0302018700c784e74000a12d700298009c009a07190396824841a2200f7048181674005611e304988220c113e0e3b07c084024015612e5090281c0c1ef20f710410803cc240e0449022381d64084e04230860814cc01f2031307bd84ff411260a2104788233c1c7207cb00e281bac003a0a1f003183f5a01f3067d034d80b9c05e213dd0053c2bfc15fa0c3b0053403ce092e0007000180004001a017b00c38063c273a018100028014c004e002b00268344425ae00f70498802ac25ca0703041081cb400d20719033e81a6c1242090302ce8478c1106089f071d8226c0876042f044b82754062608cf042281f5405ce07cb09ee82bfc15fa0c3b06ae84a7c02b201c100a78140c015f052d051984b8a01570d11096b803dc113e0f81002681cb400d2071904908240c0b3a002b08f1824c411060e3b0426820bc015e120702248111c0eb2119d02138147401e60313044980bd4119e07cb00558237c07d608ad079b835440dd601e907bc8287c01eb00630682402ae105e09030804819f40d36088309ee823c415fe13fb057e83e54015500f383ac820bc0cfa069b017380bc408e6047509ee815fc0b020aff00f480fa407da0afd061d840bc004607c50585402be105e089f07c084b5c0e32067d034d824841206059d08f1824c411060e3b044d8225c13aa0313046780b9c05e207cb09ee82bfc15fa0c3b0011835741612008b01168109c088a05210055812a4115e021907e9834340dd500ab848181d64255e03e9072d8354403d20703003dc08240455004d84908344425ae00f7048181674005611e3049881e8c113e0e3b063e82e2c086a02f907b983d9c0b5a02e70178811cc08de047501ed80f64240e042704fc8124c23f6004d003083dc423b20b7d04f6801ec179a0715038681c84104201a901278036200f70883003d81c9c0dee141d041081eec014f002308ca8357200f7059d0490824c4049e054904a4802bc0356118d0079814b4136a04ed027582084006600f503738287c04de00ab003182ecc014e007b0814402be015e07608079c46340a5a04eb066e80364076e025303dd8008c16120d5c806cc00cc016f00f5092440186126207a309588018414a100af88fa83bec0f7600588026c240c113e0b8b01ec8167412420931044183444109a0521002681c340e26072105d4825940afe058100ca80fa4255e06dd06c984ac417f608b305e680b1c25aa07148026c240c113e0b8b01ec80f6c0b3a0931044183444009a00af039484604097204c108e383dc2015f059d04908220c049e054904b2815fc0b020bab032f80fa4246e12af04da8364a009b082f042681674009a0727039a8092c0406054904b2815fc1756027d052a401360b3a088301278152412ca057f02c081984175603e90137809ec23e611f5069383e120057059d0490824c41a2212d7007b8240c113e06d1036281b1c1e220c7d05c5810d405f20f7307b3816b405ce04730237811d407b21207021383e2413f2049308fd81b2c0db2024f02a481f14129209650026802bc116608b10361846340a5a04ed027581b0419ba002b005b82f9c0d9900b7816080b3c17a60aa102be402be12420931048183444113e11d904678391400c312eb0957401360d9608490290815fc03d2019505de809dc13710027824b8001c1a22000300008003402f6018f09ce80604030e0005096b8014c01ee088304818227c1c760027001681b440e5a071903bd801a4109a01db04178013c009a077d09158018413aa076506d28481c089208b303ac8108c119e13f301ec83eec09be0b4f044c8251c12a20c3108ee8311408b2045b03818167c24da0dc108e480e5c1eae0e390946401860ef6084d03688076c009e004d091581df4105e072d033e81a6c0e9606b704418240c1a22089f05ec8080c034a027d0116826bc2476098308fe81c0c15fa0b7108e1822c415fe03d9090381124088e08cf06e782ecc0eb20427021181f2c0f1e023f012183fa41f8a04de8027c1b440ef6082f048982464202e07030375808b41cce12270a09401360b2e06d103bd820bc03b6067d034d8220c12061009002684f7415fe0afd06ae808b41e7a004f0733827540eca08b3090f848c2009f089f0381822c407fa09ab050784b3a009b06d103bd820bc0e5a0903046c8237c07d6128b0734835440dd6075907bc83404244d002d84818125c113e0c7d05c580be428ba0f7307b380f640846046f026f8254c23f50027824b8001c1a22000300008003402f6018f09ce80604030e0005096b8014c01ee088302e7817840bca05fb03058183c1206089f071d8170c0bde061104608231c119a092f0495824b40c3606050300800b4015e061d00ab8009c0d7606a103a781a0c0ef60ef9039881da40e3a124b03ae82c0418fa0b8b021a80be423b200f303dd8008c0f8a05e7055380bc407b205f902e08317c0f0e05c5002682c241ad2063502e480924034a02bf01378022c021a0aa905ed8474c17a60bb302fa8296c155a05d90383814e4047e095705e482dec009d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f5046781f2c015608ad037580adc032a0bd300fc838a20157072d033e81a6c0b3a092104418344427ba00ab095782bfc07d20c3b069981c0c09f61405061f401860eb2088304818227c05ce00f904108209c0e0606eb003080c0c18e1010d83be84b5c00d20719033e81a6c1242090302ce8478c12620883044f838ec1a22089b021d810bc112e) (ReplayFast.packedGroup 1 0xec1674005611e3002681cb40e320069000e81df42456006300868481c0892044703ac8109c084604d702678212400c2031305a7822641126))))
def a18 : List (Nat × Nat) := [(14,0x7e83c41b00d506803241820b605a02c01500a2050026412408a044021c10808003c81840b205602a0120080018), (19,0x3f41e00c904c81e40b2018), (22,0x1e00d706a83401920c1054026410e07902c8158090018), (39,0x7803581aa0c906082d81620a804c821c10006802b0140090035), (61,0x17004001c40d8068028013c06002f), (83,0x164815009204502100f2068026811006a030014805002400a), (87,0x4001fe0fd07883b81a00b004e023410e070), (91,0x3f815c08003f81d80bc04f01b80c005e026), (108,0x3f815c08003f81d80bc04f01b80c005e029), (121,0x7f02000fe07603881b80d806802f014007c030), (122,0x9482b00fa06c01a80b405200c), (124,0x6b035415009904a824811408403c81a00ac04d02200d4060029)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x109013884bc41eca0a31013680cc40137009b05904063e115602d9066c821ec206e078103978062c04460bd100f681bb4031e0eda803ec136c09ba02d9050b8227c133a042d021b80644016a007d04888245c06aa030d018780bb405ca02f7024380654099601770055c1dac0e660709005581bc2032b087b043f821f411020acd035c81a740cfe074d03b38375c029d007d816c80644083e089f05ee81f5c00f90191838f81c6c033201e90259829b4099602a1022782e8c142a00d700c0c3bcc0db9007d845580b64016a014f02598132c089e01770399806040de200c9091381f2403de023301a78399400fa0ef080c0c02d405b2031705f88050c05da018080a7c0b6410f6103703c081cbc03d2018b05364004e05b2089f04ce810b4000a0001024b816540026077503b881c5c188e144d06678006e0eea00cd03ab807a405b20cd905da805dc17460a85026e842640035001382168165405b20cd9000280004092e089f00b88018c289a001302d4833ac09920487025780c4c05ca04ad00ce80106033e075e8009c0004085a0cd902ca805c400c6144d016c8285c113e099d0002810dc10f6087f043e8125c096604cb000982444122e004100a781d7c0e260da9039381d540dfa07cf00c58399a029f017102ca80b64033a0191005a8053a0323071f038a81bd40dba0e67015082852029f017102ca80b6402ee014f03b581ccc0e1206f100b5802ae1cce00c901a74010602e202d9050b8227c133a0cd900008125c04ce0257026e84264088a100f00204004e085a00050000833640b2a017100318125c096604cb0a2680b64142e089f04ce810dc0c1e087b043f821f40156075f0389836a40e4e075503e78004c03160bd10372822a4031f031700c44062e016a00cd011b809f41a6a0f6501368026401360b2280c4c088c17a2018780f68050a0027025703188004a0157042d00028000419b2059500b88018c092e04b3026583cb4289a02d9050b8227c133a0ba702198183c033a00ab017f8122c0c66001300c2802d402fd0185838f807a414da02a105d18285401ae0bb9036e405fe000202d900b88067402f20cd9044f805dc0e66017d00b5805fc0de20181806480d3c244d017f843d821f405b20177034281a8c10fe0881035e81d4415920d5903c78373c15fe0afb058081ccc1152031705f880b94060604ad08408202420d6121d07858050c03e20a6d051e8033c069d017d88a081bc402b308a9018b8056202f30cd90215822441116114100bc81c7c0dba01e90536828f40542017b806b82e8a02f3114100ac81bc402ef01e900668340c14d9015988a08050c03e20a6d051e808dc047200cf009b805460fca00fc80a1c292406e200cf0086c23dc07f500138000810b419b2059500b88018c289a0005024b8227c04ce04dd084c8076c002500ab8259851340b2a02d9044f82e9c10f6087d044084af4061e031304478222405ca0c790467812b409ba07d70477823941bb20935049b80b8c0286049106dc8150c0b0608590136809f40446122700f8807a409c2036303784018e05b2078103b381d6c033201e90001401060b2a0911048b801040156014f00868018c0db90041843d821fc10fa0da9039381d540dfa06e500208038c244600a080a7c16540156010d00cc807a4019a004d014980a740dbe01458071834d2021b059503c081dac0de204cb010481f2403de019d04f5402ae0e1206db0031c066400990013844f81114111e03130243816f41116089102e68187c085a0595016c8285c133a0cd905d3810dc086605c302fd821ec10fa013301ae8233c0662038f01c882edc07020013038f81c6c0e2601990265801340dba0a63006b823dc00c304ad047780fea009b0bfb014f82852002705d903eb8121c05fe02d9043d821fc10fa0881000981d7c0eb60da903938033409960c2d001580e141bb204ad047b801340dca01eb0029c2a14052607e905894013606f60a6300f98005a005700e706358005602160d348009c165405b2001303998066403d2002a8009c122c090e02ff031a818b40b2a02d9030c81844002605a3026580674002a076b05f1800ae019a002785428008e0526001b83f2833da002b0613082f8174c0bda062702e4812040c120487030b816fc0b8e05f302f3816540c0202d90321817940bc2062b0302817dc0be2060d043f821f41102063d000a818fc070a0dd902568375411ba08f702ff8006c0c46037b02eb816bc0b6e063702ee815940751001b80f88005e12b204f6800ac0b6401ce0c6b01018042c028a142f051882fec019e037903784004e19d6058703c081d9c01ce00078101850ba000b0001046581fe41262092f049684e8c19b2099f081b81dc40f02076703ad805c4033201e90001850ac0da60a6d005d80a84045a029305cb8033400410003843e821fc0cfe069d058081d6c0f02074d035c82b341102089f04ce8285c0e36072f005a80334150a029303f280a74053e0cbd0609804e200030497044f8001c1a2200030000800140026001b00c48062c002a001700bf80614145e0027001583d4c0da60f0d03bc810d4240e075b03e28013412620921073e81674241a0f73038d8109c00460b0908f6401361ea60779021a8481c0eb607c5017c81b4c110a0883048183444113e11d50a15820bc1096005304fc801341b4e0f730211811bc219e0d4f039780f641f760bc903b384a7c0e090053842581b4c105e142b048184b741ba6141501ec830bc0dd9004d84638055c119a08c1048183b4420120bf904fc400ae0ede0771021a84f62004f000300038344400020005051782214030a017f000b800540316018904818125c113e11ad048e80f5c1e1a077103bc82dc41a9e0435017c8358c240e11d503ad8212c004e0f73068d8517408de09f906e64009e1712070504128230423b20b510199846ac003b04010006c47f41ac1000580008240c0006000706888125c113e0e3b0006805ec0302018700c784e74000a12d70029803dc110600270498824840039) (ReplayFast.packedGroup 3 0x2030104806a40db500cf806680c5c031202a10149807b403d601428064c1f5c016a02d904ce81dac0e66011b006781bc4019201ab011b809f404660a3101368024c1de101ab843f821f411020f3d073381c240353137f04788101c032212f101a680c3c070a01a582b38067e0ac60db880c8c101c06d209290665836e2019f087b043e81a140d46087f044081af40ea20ac906ac81e3c1b9e0aff057d802d4115602d9018b82fc405da0191011880d3c019e00c901bc806540e120197810483c62032b087f043e84dfc14d50191818b821ec10fa06850351821fc110206bd03a882b241ab2078f06e782bfc15f600b5045580b6404460f3d0733813d40e12014309bf8032400ba08f100418101c06c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7d700c7812cc0996049902508128c019200cd0067806a4046e02a1007e828c405260295040a8205c106e01eb08838062c0dbd01a9843f821f411020bd1079e808940dce) (ReplayFast.packedGroup 0 0x64c21ec17ba))))
def a19 : List (Nat × Nat) := [(0,0xfd06482640f2059), (1,0xfc070035c1980c906002a414009904282000f207403601800b80500278104060018), (2,0xd706a034419c0c9060026410a0790300164082018), (3,0x1e00c004001fc0fa071028013c09a04101f00dc06a030), (6,0xfe06082fc16c03f), (9,0x3c01ae0d4066032418e0c0054828013208503c81c40c005902b0120082018), (10,0x9b830010007d02080f806e035), (11,0x3f01f60f0076839019806c), (13,0x7e03c01c20dd06b83501a00cc064830015208804281e40e807102a0140082035), (14,0x6082fc16c03f), (17,0x7e033010007d03a01b00b80500268110078021), (19,0x7e033018008003e81e40e806c02e014009a04402080f006a030), (21,0x6002d810007f03e81e408203801b80d404c016), (32,0x1f80dd06601740aa04c), (38,0x7e033010007d03a01c40b8050026811008202d), (41,0x1f80c004302000fa07903a01b00b804602080f006a030013005801c007), (48,0x1f80dd06a03301800bd05a02700b803c), (49,0x7e03801ae0ce06603241800a9050026410a07903a01c40c00550280104060018), (62,0x7f83f01e00e906c035c1a00cd064831c1800a9050026410a07903a01c40c00550280134082018), (77,0x26a08603b811807e0370130038010007), (85,0x7e03e01e00ce06002d81680ae05602000f807903a01c40d005002080e006a014), (100,0x7f83f01f00f007483981c80d806b834019c0cd064831c1880c005b02d01600a9050026411808804282000f207403881a00c0055028013008c04101c00d4060018), (103,0x7e03c01ba0c005a02c015a0a9046021410007d03a01c40d005c028010406a030), (134,0x3f01ba0c005e82e816803c), (161,0x7e03b01ba0c005a02c015a0a4046010406a02c), (162,0xa0030010007d02080dc06a02f), (167,0x1f80f807803801800b604281e40e807103401800a004d023010406a00e), (168,0xa0030010004101e00e006000d), (172,0x1f80f007203741980c005a02c015a0a904282000e206802e014009a04402080e006a030), (187,0x7e03c01ba08003e81d00e20680280134082035), (188,0x7e03c01c80dd066032418a0c005a02c010a08003a01c40d005c0280134082038), (189,0x2f80fc06e82f410007d03a01c409a041), (190,0x1f80f007203741980c005a02c015208504001f00e206802e014009a04402080e006a030), (191,0x1f00f007203741a80cc064830016c0b405802a413209704281e40e206802c81540a004d02080e006a016), (192,0x3b01780b4054821406802c), (194,0x1f80f007203741980b405802a410a08003a01c40d005c0280134082034), (195,0x1f80dd06002d01600ad05202300fa071036810406a02c), (196,0x2e00fc07803741800b405802b414808c04001f40e2068028010406a030), (197,0x5c41f00c004302000fa07903a01a008c04101b80d401c007), (199,0x3f01f00f007003341920c005b02d01600a904281e40e807103401800a004c023010406a00e), (200,0x3fc1dc0e607203781ae0bb05782ac14407e), (202,0x1fe0da06b82bc15a0ab0500270132085), (203,0x12e05701c409e04101b80bc01c007), (207,0x3fc1f60ea07303901760a2), (210,0x1fe0fb07303901760a2), (212,0xb803fc1e00e907303901bc0da06c035c19c0c705602a414009c04c823c11008504001f40e20680280118060018)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70d038981c8401ce01ed00fa8034401ae06dd01bc80e0412ee082d006881b740e1a0249007381c4c05ae00470136809d404ee0c330534407d614b20a308023c1c340cda06ad034781f5c116a091f043f8220401ae00c501bc80e0406c20977093b801f4008e0ad9057f8043c0f1a078b040a82eba03db01f900fd81b7403d7052f00dbc0e2406e901ad816b81f5c123e04d90066806cc035a07e7041680d74071e0cd30297406ce05ae087f033a81d840e4e0e010015801f419a101ad816b8247c09b207a10440807cc03f201fb00f0807d40a5e014301c7813ec0de606df04bb836e40056085b001c843d2031f02d704478227c1d2a03dd04ce8247c09b2077103b3848440eb6071b00cc80334012e01fb066a8000a012f052b04c48169a012b02ff048f821ec10fe087d044081e040d7a06a3056481d440d0a073306bb835640f12078f0073809241b9e0aff057d801f406ba03310635831940fd2010b03f5827a200fb087b043e82bec18760039058c84bea00bb089f024b8326c111e10b10448810ac09b21063021680014174e0437043d821fc10fa0881000080b6410621433002e81fd411fe0901048282b340d72069d033f81d34206e0c5503b881e040ece075b03978375c15fe017100cc807a4150a004d038d81bb426c603d3061d800e40c960311060a80bfc07e60b13014940176085a089f026c8418c286602d9024b8326c111e10b10445822440856091f0002810dc0002099d00998233c06260e9500f881f5c05fe0487005f8017400fa071b038b81c4c19d604cb00cc81494009a06dd052483bcc11ee0093806b80fea00fb14330418801f40ee207570265807a4176a01f2803ec227c123e08cf03eb82674106204d90031835dc19d604cb0292830b400e2007d00a181b94012301e900f9401f6106202d900f58013403960a8503b081d540542020306c0401c6019a0831016c8247c10f6087f043e8076c0442035d0542807cc0526033103f482c4c1b51005d816c810b4086e087b043f821f41102089f03c081dac0d7a06a3056481d440d0a0733038f835dc108e0b0106ac81e240f1e00e70101809241b9e09ad057f806b415f6005d0198800e412ed005d841880b6420d6121d00874004e085a0437043d821fc10fa088100008125c113e001303fa8230c119208ff048082414159a06b9034e819fc0e9a077103b381dfc07720dd700b8801740eb61063026e8136c00e20073817480c74148d007183ad81dfc133e0781066c8227c0e36018f005a80334216200fd0446808dc04460bd100f6829e40dd9005d848281a7410fe06b9062a82bfc11fe042d03b3821ec0cfe074d0440821f412020acd06eb81dfc133e0781081b82324118607f5066c810dc0f42089f00cc807a4150a071b001080ba407a6031d01888420405c202ff021f84bbc03b60c3b0591829b20027042d00028227c092e0ba7021b80004133a0a1700f88004c083e1063026e8136c00fa078503bf83a7c0ee6073103b480b5c0f9e0ccf043d83a7c0f0a02d7038e80334013600b1043e821fc0d0606a1058081d3c0d76088102508128c00ba06ef0778801c400e6008f013680934012a0093004b834d4053a0b11014a80a4c0fc607e90433807dc19260af301a84023e04ea0f6505188023c01220b14802ec02c4019a02d7045580c5c122e0bf101768053c01060293002e8042609ea0a78804dc02c40212027107b2828c404da0099004d4053e0162029d014d80a8c036d007d826d80004113e099d00f88285c19b2042d00028125c05b2007d02d4806cc029d0013850b8227c133a042d000280004092e0595000981e140efe0731016b85134199e000103c281dcc0eba0199064c81e3c10fa087f034181a841602071d03a781aec03e20cd9044f807fc18f204dd00b581bbc122e020480b5c0664016200cd016b807e4142a01f3014e80a6c0546016b00db40816016200cd016b822041152031705f880b94095a08ef040480fec17d20a85014984874053a0cbc80ffc1d740e3a0785066c810ac1122088b00f9807ec03f200ab0377407ce019a02d70013407c602e201ef862381dd2036702d900008125c113e07f101dc8211c143a04c903b581c540e52076d025b8128c150a00b5007380924043a0d2880a7c136c05b205a9026e8285c113e099d066c810b4029e071b038681c840e2a0a1d00738080c049204b704d74053e09b602d902d481374142e089f04ce810b4029e091101aa80c34061e02ed0243833ac0191014f821683364142e02d900e980334016a05a904558227c133a043705ee81f5c029e0a1d02648121c094600cf018980bb4036601e585e88075e044a0bd503794053e029e018e80e9c1dac0e66011b03c4401f609b604dd045580b64142e089f04ce83364085a0005021b821ec0002049700e9801f41d0a077503b881d8c0e2e072b03e78311c096604cb00c582f440dd20317048b8062200fb089f024b80004085a0cd904ce8074c02e2007c80e9c22ac05b207f101dc8211c096604cb03b581c5409460a8500f6807ac0dce03170055c245c0285007d826e80b64113e099d066c810b400fa071f038d812cc099604a3005582444122e06dd00d580716054201ca8055c227c133a071b02598132c094604a1024c8285c0e1a00b1038f8136c09ba08ab016c810b4086e043305ee802ac0542027d011d808c404da024900e28072c0dba031700ca80702039700d105ce407160fae0715033681c440d5a068f03d0840b40dea08050944808241e320153059b806e610a201b880e0c0dd406f204f500d4c035c052500ab84ce81c5404460bd100d48399c03da0317037a8065406e9007d826d8137405b20a17044f8267419b2042d005a801f41222091701aa80c34061e02ed024380324099604a3005580334035601b3815080d3c052601b180f581b7a03570bd107c9402ae016a02d9005540326016a02d903c081d9c0e5e0705006680d3c1ccd007d805a801f409b604dd04558107c05b20a17044f8267419b2042d021b810cc0191) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10b1002e8011c0fea08ff048082414159a06b9034e819fc0e9a103703b881e040ece121103ad81cbc1bae0b0100b880b5c033200b100c7807ec012a071b09b180f4c105a07b9001c80c441a1202ff03e382c5c16260b11009f80a4c14d201210062839ca031f0781016b81a7410fe06b9062a82bfc113e10b10397819fc123e04d904c48025c0f0603dd01888312c05fe007c804ac0334033202d70215807ec19aa01f28023c0174113e0497064d8223c2162088b0448810ac09b21063048f810b4000a0ba7021b810cc0002099d00998233c06260e9500f881f5c05fe0487005f80f74012a02d700c7835dc09960c2d002381fc40fe607990542806cc03f201fb00a184c8a008f02d7048f81364035a) (ReplayFast.packedGroup 0 0x2ec2244111e))))
def a20 : List (Nat × Nat) := [(9,0x78035c1a80c9063830015209904281e40c005902b0120082018), (35,0x78835c1a80c906383001520a004c82140f206002c8120082018), (46,0x7e03c41b00d706a034019c0cc064831c18a0c00548288132092045022010c08503c81800b20480230110082018), (56,0x3f01e20e8066030015e0a9052022010a07d03c81d00e206902e014008c04402080d402c00e), (57,0x3341920b50548264110085), (62,0x56805b025c10a07f03c8118082037014805801c00a), (71,0xbc830010c080023010407803801b80cc01c007), (72,0x1f80cc06001f40f207403881700a004d022010406a030), (73,0x7e030017a0ba05a02700fa041), (74,0x3f01da0cc064831418008503e81e40e80550280134082035), (75,0x3f01f00f107603a01c00d006002c0100070), (77,0x26a0f8060021810007903a01a008c04101e00dc01c007), (85,0x7e03b01ba0c005a02b41520a4046010406a02c), (100,0x1f80f8078038019c0c005b02d015c07903a01c40d0060028010406a014), (132,0x7e03341800b405802b414809c04601b407802c), (167,0x17d07c030016808003c81d00d004101e00dc06a014), (181,0x1f80f8066030016807d03c81d00d005902a814009a04101b80d406002d), (212,0x17c07e02f410007d03a01b00b8041), (213,0x5c01e00ce05702b010007d03881a00a0030), (216,0x16c0ac03e81c40da036), (219,0xef07602c015e0ad052023c11802c), (220,0xaf03780fc06002f815809601e), (224,0x2f80fc06682c015a0aa052023010007d03a017008202c), (226,0x17107e02000fa074038817008202d), (229,0x17c07e02000fa074038817008202d), (233,0x1fc0fc07c03c019c0b604001f00f207403881a006a030), (235,0x5c01fc0f006702b0100071034014006002c), (242,0x5c01fc0f006702b010007d03881a00a0030), (245,0x7883b01d00d005802bc15a0a404782300e002c), (247,0x1f80d405a01e40ea054), (248,0x1f80d405a01e40ea059), (249,0x1f80cc06001f40f207403601700a004d022010406a030), (250,0x3f018008003e81d00d805c02080f8078038), (255,0x7e03c01ba0cc06483141800b405482140f207403801700a0041)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6d03e7808b41662002f00244012e006207e103eb81f6c05d2088901728233c006a04990115805dc0e1a0715036e84a54007f090f037a400d610fe087d0478800d4268e113503ea808f41845003583e781f34009606e68018c3b3c0f9e06cc8007c10fc1f1202d9066c810b4000a04370219821ec10fe087d00008125c113e00ed001880bf406960979095e80c3c03e2088d01768222405ca0557026f82154128a094304a58335c185a00b50007800fc096604b5025b823c4013e023f03f68211c0e2a13470854808040dce00350025c08f40dfd003f816c8335c185a00b5025680bf4257a0cd9043f821f419d605a902a0812441b760841001f81fb40fe204cd04238212c02c20163036681c540cee06b3022980334150a0dbf007e8077402560103013a82d1c009608650136400fe10fe0dbb042081ffc0a820ec10616812b405fa0cd9043d821f40f420881010c804e4007e0e8500b082b5415820abb06e582ad4048602250356819b40e2a06f5056c82cc415f60e6703c6800bc15fe0237011682b9c00920ae104ed83d92044b087d0112821ec1102017701198114c078a0dbf032280d120487087f043e841ec11e2023d089a400fe10fa022502a083b0405fa087b043f80804007e003501e2808cc0dba06f5083d808f411e10233843f821f4110200cd00bb8114c1b7e065b032a8021c074e02330493809061e7a05848100c1ee41636004a809cc21f4044a0ec1043f84cbc0d9a06c10066805dc035a02010229822fc121e0dbf095981b0c0c8a01388007c0b6419ae00b506168227c12f202e504448223405fa12bd01a58336410fe087d0007812cc096a04b704788027c047e07ed03f88211c0e2a1347006681ecc24a600fc811fc21fc10fa08f1016c80864046a023d03738520c0de5023d848782922046b087f0a3c85162013f06cd0a4181b62001f07fb016c8335c185a089f04bc80b94016a04ad044480bb4111a02fd095e80d2c19b2087f043e81e8419d605a902a0812441b760841000781fb40fe204cd04238212c02c206cd038a819dc0d660453006682a141b7e00fd00ee8040c02560c4103d982cd2001f087d0112821040ff612bd016c833640f420219011a8027c001e02310066805dc08a60dbf03e082cbc103e1391004583232046306ad033682cba044b065901188114a013f084103ce81ee40f66004b0137808b404da0a4301128027c10ea023b8157808e610c20a96811ac21f4265e0ecf03668033402ee07b30229808040463065706df40866038a0bd08100c3b0410f6087f043e822040d820a79045f8243c256606c301a2804e611e20e6701e2808cc025303a30043402d605fa093504998124419d6008382a0816a200630433021b803b4087e0f89016c810b4000a087b00008125c026e02ff017b8121c19d604cb02a9816a409be085504a18253c1296003100b88086200630c2d066c821ec10fe087d044f804e4093204a10523823c405d202ed00188211c0d9a0729006984d1a0063022f0066802d410fe087d0478822ac05b2087b00bb8114c1b7e0031004184d24268e014f01a78072c1cce113506118243c14f1008383dc8034c21520729036f84d3c14f2090f037b400c6107e00cd005a80b6410f607a1035383b3c0d8e06cd00c58026c02520bd101128021c010602010018408be10fe087d0478821ec110212a30347819b40e1a06c5057f8034c15f50139816c821ec0f4205950110807a414da02a1013e808e403960297011780b841d2a07cb0454802fc027206c1036f809b410d600d30439809341cd9022f81108165405d202e5025682024127201408110c21ec10fe087d06d481c9c01a606ca80a0c0b6410f607a100f4805dc14da068f035681c440cda070d036281c540542027d00588034c1e0a0ba3014b809b4167a00c50155821cc050d0137844f84af427e100ed87c480b6419b20001024b8227c206e03b90369802ec026e02fd01a5825e4064e030f038d82234111202e503768155c09be094b00d6822fc121e00ed0382404de0da600bb09f880bfc040d00998219810dc085a00050009806cc05b20001024b8227c20c604450821816540856088f018983a54090e022103ec8088c19d604cb02aa816a4185a022b00f480264026e0171012e82f0c028210208115c21ec10fe087d06d481f3c0ea90223881b81f3c0ecd0221844f8125c085a000502228223c06260487017f83a54208610630219810dc002601b3016c821ec000201f701028081c19d604cb02d4830b40132021d80b88097404330bc307428082601a6072a804cc07a4113e0445044783a54017e03130245810ac085a106302ca8410c05b20cd903d0801340412013d00ed829b4046e02a1013e808e4045a02970136804dc027e13910155821cc0f7a07e303f2820fc00960a6904328026404a20691036f82cec0427090f080d404f61d9e06c7036681b04121e013d036140826113e0445021580b6420c6042d02ca8013403d2088f074a8410c017e03e10189810a411160891066c810dc086608cf00998082403b60a6d011b80a8404fa0239011682e8c04da0137006b81f8c0fca0b690025829a4041f0099036f408260902048b044081b1c0d820a3d01f780eac076203f30256807d41bb210a300738318c070a050b06dc4081e10f61037039781b4c285600d28102c21ec10fe087d0987836a40e4e01db0069407de10f6026902aa8287403db103703978034c0da501b3816c8336410f6087f043e8220400020497044f81dac0dae06bd035182b240ea2068503ba8211c017601db06ac805c40f1e0dcf057f82bec187607cf00908063c05fa034b04bc80c3c0e3e088d01768222405ca055708548137c0de2094b00d68243c0cc6070880d6c2d6c14f1018f836b802ec0e66005d09f84048610f6087d034281a8c10fe0881035e81d4415920d5903c78373c15fe0afb036b8227c088a1043044781ccc0626005d817f8034a0027042d0002810dc10f6087f043e8220400020497044f8004c09b20c9b0831810ac00b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12f5084281d741122088b02148223c0e620ceb00cc80c4c00720555017f8087c04020b19058980f8400a2025700ec80754014200a3050a8038c010206ef0383800bc121e009900f082fa4168203f30076c21e40529009981498012601ae0a3c8007c004c085a0005021b810cc00020497044f80b640366009907c48003c0fae07e101118012c02e20049017e825e4061e088d044480b940aae04df066b8252c185a00b5010c800d4096a12b302d4833aa0093042d0018802ec0446043f07c480b6419b20433009b80bdc090e0ceb02658154c185a04df042a8253c129600488025c3a140f9e07628024c00c40fc207bf03ed81e84113e021900258291c05c2022b0454807a402ee06e7035481a2c0dc6) (ReplayFast.packedGroup 0 0x2060f0a02d703a781aec0efe0cd9043d81e84092e089f0831811142086))))
def a21 : List (Nat × Nat) := [(7,0xf006b83501920c7060028013208503c81c40c005902b0120082018), (9,0x35c1a80c9063830015209904281e40c005902b0120082018), (24,0xce054021405000f), (26,0x1d80da067029013c09c046021405800f), (31,0xb405882b406802e), (36,0xfc07803901980b0056829011807d036010407a02c), (37,0xd406702140a800f), (46,0x6b82a013209704301a008c04101b80a401c007), (64,0x1f80f0074035c1a00c906002a014009904281e40e807003001640aa048023010407002900c0038010007), (65,0x10107e03e01ee0f006b830016e080), (76,0xbe03f01e00e406602c015a0a404602000fa074036017008202c), (79,0x7f03c019c0a803c81c40d005e02300c005000e), (90,0x3f01f00f007083741b60d806b83401800b704c82000c0056), (118,0x17c07e02000fa0740398170078033), (144,0xfc07403601ae0d006482a014009904281f00d0048023010403000e), (148,0x2680bb05b82d016607401e00e006a014), (155,0xe907083601920c005b02a014009904b01e4082018), (158,0x1e00ce05b02c415008504001c40d805002080c0058028), (160,0xff07e03e81f00f006e833816c0b405402140fa07903a01c40d005c02d014009a04602080c002c00e), (199,0x3f01d20d806b830016c0a8050026411008603e01e40d0046020806001c007), (214,0x7e03b01800b405802b414809c046010406a02c), (246,0x38016c0a804302140d0060023010402c00e), (251,0xf906f03401920b905b02a014009904281e40c0059023010402c00e), (256,0x2a010c06802300e0060029013005801c007), (258,0xe806803301920b6054026410a0790388180098048023010402c00e), (259,0x3c01c00b605402140f2060023010402c00e), (260,0x6a02d8150086034015008c041014805801c007), (263,0x16c0ac03b80fc058027), (265,0x2500b605882b415006801c00c0052007), (268,0x3f01e008003e81d00e206802e014008202d), (270,0xfc06a02d815008604281e40ea059023010402c00e), (272,0x1980b605402140d004c023010402c00e), (273,0xe006702140c000f), (277,0xce066021409800f), (279,0xda05b02d015009e04e02140d004602080d002c00e), (280,0x45c16804201a004800c004), (282,0x1fc0f006d033815c0a804f027010a08003c81c40d005e0280118070030), (284,0x3d80fc07703901bc0d406402b010806c022), (285,0x3fc1ec07703901bc0d406402b010806c022), (286,0x3b01760af056829011802c), (287,0xfe07e03c01d80da06702a014809e04e023010a07d03c81d00e206802f01700a004602080e006000e), (288,0x17007f83e81ec0f006f02f810007e03881a00a0030)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10a903788246c035a051f0277828740992075f0257830620073042d000280004092e089f0831811142086042b04458223c06260e95017f8121c017e003903ed81f740fae07df03f08088c0062004b01158233c1aee0ceb0265805c4122a091b016f80674256a004d0077800ce00660081812481bca009b076b03ea81c220073043702168227c092e000502228223c0626048700268185c1d2a00bf02408122c05fe104302198000403ee00810043835dc19d604cb0616800e402e2025d0051c3a140ea60776801cc0004000a049708218227c088a088f01898020405ae0e95005f80f840c6a06290304818cc05fe088b0448810ac20c605f7030c803a40072022100518029401c607288052c20b405ae087b043e8220401a612ed01248039c04da02750151828c414d20a15006b8031401aa0815001980dc4220d00a3844f8418c20860445044780c4c05fe02210416818b40c8202d7032183a54017e03e1031a8179c0c12063302df80bdc0b7a042b02f9810a41116089102e7817dc0b8605fb02f8818340c220523028c807ec119e013303138188401460729039a8210c14e601f300854028e044201fb0310820b40c5a0613032080b5c0c86063502f28173c0bee087b043e81e841102063d05378034c0b9612ed0124829cc01ce026d00fa809d40546027300668034401ae00c5006a829a4052e00a502ef8028c102a027f03fe801de0e8e0efe801cc0b5c0c52089f024b811140856104308318000404ae01d900ea800e400ee072903938038e108600e30077c285403f201208071c227c088a088b04488410c01de06de803bc0b5c113e0445044783a54017e0313017f810ac20861063003b8048c142a01f900714048e05ae089f02228223c1d2a00bf018980bfc1116089108218418c006608cf0099814bc0246038901ba84c8a00670915048d83c940dce06f300198085c24aa0b748091c227c20c6104302228223c062602ff003b810a4111608910215821fc110208cf0099814bc07120509027d80dd40dce06f3035481a2c0dc60669003e82bfc1b9e078f057b8048c03c2013980a98057c027d00398416818b40c8202d703218227c088a088f074a802fc0bce0609031980c4c05fe05bf02de810ac0be604290445822442086106302e7817dc0b8605fb02f8818340c220523028c8233c02660627001c81ca40e4e07350421807ec14e601f303108042e0bbe010b050a80486053e0b568085c1c9c0e5206130304818cc0bca060d043e822040c7a06df0272836e400a203ef01d580ec4095a00fd849c8318a00a3037901c080e1c0b9605ed0028400e605ae089f02228223c1d2a00bf018980bfc085610430831801dc03f60039050a8038e053a029f09b281fc417490077843f819d40ec20e01003e400e620860881043d829bc0b96082d016b8227c088a088f074a802fc062602ff02148418c0f4201fb007181fc4108613230542819dc0e8e0697035981db409ca00e70087827a41b7201f5001c8042c10b600c5059980294073e00768071c07ec0c4205d500998227c088a088b0467820b40c5a0613032080b5c0c86088f074a802fc0bce0313017f816fc05ee05bd04488171c085605f308218179420c6060106b38173c0c0a05f702e1817ec0be2087b043f821f41102063d0308807cc0bbe002f0976829cc01ce05eb00fa8035c018a00d502f48028c15a2067703a381a5c0d6606e7055d82bec09ca037906e582bfc06c2036501c583bf40ba205d9046f816bc1b6a05fe8051c039c0bd605e702df817c410fa0051088382054036a0b2d04f4401460bd205d502e3818041ace0605027280de41c5e036501c58038a005f089f02228223c062602ff0448810ac20861063043d81e840f3e079d03dc800e4043e0b19058982c5c00a200a3014b804fc005e086b043c82d0201d30641016b818a4113e0445044783a54017e10430306818640d9e06c7098784cf414e600e70074803f401a201f900fa403f6113e04450445822440d8200ef848d80dd4119e013301c4814ba01d305eb03668210c0c5a0613016b8190c113e0445044783a54017e05e7018980bfc0b7e05bd04488171c085605f30821817941116106303008359c0b9e060502e1817ec0be2087d031e818440a4601fb004a81464119e01330310807d40bbe062700688035c0baa06c102f480de41ab6038101b280e2c1c5e05cb0071c17440bb205ff02d74021e00020437021680014092e1043044f81114111e0313004080b5c090e0e95017f807dc009a00bf04458224420c60433043d821fc0f4206b9034e819fc0e9a1037062a81dc4242206d303ad81cbc011607b9001c82bfc02e200ff00cc820b404ae01d900ea8087c16260c650028801f4119e0133004b8285401d207830280807ec012a0385014b800bc0502028305a04020605fe087f044081e040dae06bd035182b240ea206850399835dc1ab2078903c78395c00f9004d844f8125c000a04450445801340fae02230467814a419d5004d844f8125c000a0445044783a54017e0313017f8222c1122042b08218418c10f6000100fb8081407c20081010e807a428660831016c821ec10fa088100438022c1aee0ceb0265814a40a4a0c2d00268038c01de00d309768092404da0275013b830cc13d100ef839481b7c0e6a0ca901018295407e60d028071c1b1c0d9a133d01018092427c20a548045c21ec03d9008780f480b6403b610db086981b4c03320d77067580134267a0529029281b0401ce037101f9807d2010306d700ed80482001f0013021680014086e0433043d80004092e089f066c8003c1d3e0773036a81da402e207cf004083e24010e02fd017f8034c0e610087836a802ec1d3e07b903c280b5c0efe087b043f821f41102030f094280c4c27e20557038e8223405da088901728137c19ae00cd08548252c016a06ef00d6822fc121e070704ba82a040206026f0045803f41462026d00438205401de00e302a382a6c025703c50050c0e8c11e10081836a802ec02e20e9f03dc800040101) (ReplayFast.packedGroup 2 0xa69006b8031401aa07e9040a8430c220d00b1816b81b1c0db200b101248039c04da02750518834d401a200d70362832a40d8100bf83698022c017602ff09f84021e1f12087b043f821f411020001024b8227c0f0206d7035e81a8c15920751034281dd4105a00bb06ac805c40f1e0dcf057f82bec1876018f01a5825e40e3e088d01768222405ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc5036f822a401aa030d0174822340286070c806ac22a40f42030301f080336064a02e08062c02ec105a02d7043d821f4110200d309768092401ce026d013a809bc1462) (ReplayFast.packedGroup 0 0x71c034c25da00d781248039c18de026c8062c02c40176))))
def a22 : List (Nat × Nat) := [(7,0x78035c1a80c9063830014009904281e40c005902b0120082018), (23,0x3f01d00d806b83401920a8050026410a08003e81d80e806c03301900b8050026812008c03801b80d006002c014806001c007), (25,0x3f81e20ce06002d81620ac04001e408203801b80b0052016), (28,0x3ac0f1074035c1a80c906383001500a004c82140f206002c8120082018), (38,0xfc06702b80f800f), (40,0x8003fc1fc0fd07e03ec1f40f807b83d81e00ef07703b01d60ea07483901c60e207003701b60da06a03301960ca03c41da0ce06602f01600af056829011e08c045013c09a02c), (59,0xce02d013807401e00e004800c004), (64,0x1fc0ac03c81dc06e02c), (67,0x3c41d20d706a03401920c0054028013208503e01e40c0059023010403000e), (69,0x1c00b605402140d0060023010402c00e), (80,0x6d02dc16609e04e0248114033), (81,0x3f81c20d806a032415009904a02140f206802a0104070018), (82,0xfe07e03e01e20ec067030016c0a8052023010a07d03c81d00d005c026811808203801b80a402c00e), (88,0x1fc0f8076030016c0b005402140fa07903a01a0082028), (95,0x1d20e006c035c1800b6054028013208804281e40d0060023010403000e), (98,0x1fc0fc07c03b01ba0d8062030016c0b0054028013209704402140fa07903a01a008c041016006002c00e), (102,0x6202d415a094046022010a004), (106,0x7c03101800b905b02b415009904b822010a038), (107,0x3e018008003f81e40e806802080f0070037), (113,0x3f81f00c0054028811408604001e40e8068023010407803801b80a402c00e), (119,0x3f019808003e81d00b8050026811008202d), (126,0x3d81e80f306e836c1a40b2), (144,0xbe83300d805c028013408802d), (149,0x7b036817c0b70530278138096049022806c033), (156,0x6703300dc06c02e014009e04d025011808800e)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x20707e907e54034601a202d7008180a6404de00e985188363401cf02a901364038e01a20cfb050a402ee0176087b043e8220401c5
def a23 : List (Nat × Nat) := [(93,0x7f03e01800a804282000f2074034011808203c01b80a402c00e), (104,0x12907e03e018007f03e81e40e806802e010407002d), (113,0x3f015808003e81d00b804d02080c005a024), (115,0x2f00f804001fc0f607903a01a007e038), (116,0x17c0bc05001f80f806002000fe07d03c81d00d005c02080f007002d), (129,0x30016808003a010407003501680a4028009)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2627 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2627 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2627 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2627 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2627 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2627 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 35, outRef (384+i.val) < 2627 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 419) : outRef (i) < 2627 ∧ newAt (outRef (i)) = (i) := by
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
  · by_cases hp3_5 : i < 320
    · by_cases hp3_4 : i < 256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hp5_6 : i < 384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 419 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 419 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 419 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 419 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 419 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 419 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 419 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 419 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 419 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 419 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 419 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 419 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 419 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 419 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 419 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 419 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 419 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 419 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 419 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 419 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 419 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 419 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 419 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 419 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 419 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 419 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 419 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 419 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 419 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 419 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 419 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 419 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 419 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 419 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 419 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 419 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 419 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 419 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 419 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 419 → wantedMask (newAt (2496+i.val)) = get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 419 → wantedMask (newAt (2560+i.val)) = get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 3, newAt (2624+i.val) < 419 → wantedMask (newAt (2624+i.val)) = get4 s24 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2627) : newAt (i) < 419 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_21 : i < 1344
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
  · by_cases hp21_31 : i < 1984
    · by_cases hp21_26 : i < 1664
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
          · by_cases hp29_30 : i < 1920
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
    · by_cases hp31_36 : i < 2304
      · by_cases hp31_33 : i < 2112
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
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 9219
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-9219 < 419 := by omega
    have rr := routeEq (i-9219) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 9219+(i-9219) by omega]
    change Replay.Sat f (wantedMask (i-9219))
    rw [ne]
    exact good _
