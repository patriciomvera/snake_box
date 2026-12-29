import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x21323e884041f47c23c755e2f917d8c3c606226112259044021f10f25652ae21d4a92544438950477a1b00b005a08e04691ec11708b04551d08e708a23911c61134711c4058a3553719538a965bb2dc15182c24d10fe07d03e41f1024812c1ec0f207683b01d40e9 else 0x75bb990f7cc677ab1f01904c817313980f7ac66771394de1edd63c1adcde1a7865c12e00efedd36e91e096e4dc97703afd4e8a566e1a99dca0db0d64a4e4b2a5812c317192d85c54b3eb20a44519481a3f9a9c8fd26ab52b58e47523312dc967ac61ec0fc47ba427) else (if page < 3 then 0x930923891e49e24b124498a4c0261130497d09784b6c2b5fbaf6d6647bc7f43fb1fe102480843621910c485d0578c346062ff17d8be45ef5f9af5d76eb2e2a233d1b0c13e09026384942304bb08bd5d84f209c137826ebd35d9ae1d6beb2b562803666a03100c859 else (if page < 4 then 0x5d3c7e57374f25d347e23e94a88fb2a85510a93548aa4b59e845432ca1a7213919c76c88f8d37092bc96a4b326092f6ab0ed276b3b51e3a5ff1e38f647a63d1aab9ca18ce2a8728399c53ce5f14997a1cca29b3659754d9cbb32f6831cbcc9bfb0bd7f6bbb59bab3 else 0xd81ebe75e3ad1d5bbab273aec09cdce8673339f9d1bb0a7353a29cf39e9cff4b373dd5f9bf2defac4b7d6956df3abe6cc363db17d87ec0b5f1af0d736b735a1ab6681343da0cd0569cb2664e8c97934c9b24e2c96a8532924df268a58c9ae34cb9d5d547f17391f5))) else (if page < 7 then (if page < 6 then 0xb67dffad9c4a30c701ce019001803d59e011569ae66ce7671b36d90ec6b625b05d7deba75a73ee7a33d09e7cf5d7b0bd6debcf5f7b1502aa18f64d9becd7641b19d826b4b5713cc77ebbe5df0ef57883c669e94e1ac0bba29c15e7773cf169bf580d9a6c7f631b10 else 0x56be4172097624fba7e140ea00c6262f92869454bea5f2e64981c6f5cc52f77304bfdcbd2fd72ec63e30922e916b74e322dd0915b73db992336e5c5fa134f5e76e3529b24d686adbfe1784bbb724c115c88bc1820b906072e3c5732b75b5300b6d22b96004ad96d0) else (if page < 8 then 0x7903c9b239918cb2e469d6aeb4759bac9d99844767612b087847c236127085848caf63c9c72e4872038e9c7ce3cc723a272e39516c8b669b24d9470237ff19ae03cb0e32f19594b6a3358f2a7950ca6b09984ec3e61a63731b77b359d2ced698b46c64e3195b1906 else (if page < 9 then 0xce5ded23811c18e366e225310d88ae6d338f76e857dcf2e750b3b9c672738b06bb7941c6de19b9837dbbb36b87f7e7bf31f93016808e4f602998480cc05730b9837a73d9f0dcf687b4e4b70d8f717b564bf256f72c9864b3318f057823c9de5386079264670baf2c else 0xc45e8634b7413c3be1d341da40a0b61e70eb412c3b690741ba4ed1fcf467c73e9c33618f4033ebc344fa30cba36d0069334693a99d44d7268b34e9a34d2e6fd834c17e75b065380c16e74f0639d2970cb2e5ab2cd969e04f381815c0866f70299bc952e8934477e2)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xcb4556eab3557ab955df285575d3d55db4f7a79c93d442a25515c9ae4df42d511c99545f271a17c9a64da9d34e5a7d64832474fba7f647f24da08c9169b324ba07c92681b4fb4d7a5e52ee9754d4c7fe7a31ef9e5c7de7931f19e7c7ee79a947462a32d19292d88c else 0xcd466a7359a63d32e6ab35ba64cd7e99f51da99cce59eacef676b3ad9cf4bb9a1d2f669334b631b1658aec5362ab1e665ac81a58b21666b50b99bd4dd782bc35edd29ea0752b5d5aec5776bad5dbaebd6932f15a9cbde90f2f3a45d225616b1b967ac965ab471969) else (if page < 13 then 0xa5ed1fb4b53fed2a4f5748f361973e88a52da09cfd47673d99da899671210d9b0822e699fad99d7a96651e10eb6cb8392b2b8dadca53523250c52c89ad7f206abbc75a86f1aa94cc5e236b06a6d9c0c96c6ff4544da36d2b69db4fda8ed4ad0b684b41da0ad179a7 else (if page < 14 then 0x27593a8d904e81e2d8347895241e150e078333a1e04b0c77f2261df46fc77b11f1ddbeb9c5e3b86c60edd83a3b55098eccd8e3b2bd255be907194804b9c52ec7373921c84e3a7143899bcad11a9eb3e6a72c67a9aaf2ea6352f59cd4b561f517565d43541b5054eb else 0x4ed27613a29c94e1a7053809bd4dca6ad3529a24cf265531a8b345922c115e8ae456a2b11548a8453a29114467233899b8cd0658329993cc9c62f3139840c0c5f42f897c0d9e5e4b2913f09f64f8a1c93de6764f696293d49e64f289013c5f62e32277b6389dcc46))) else (if page < 18 then (if page < 16 then 0x81bc0d606903381940c205afa27d0be71f2af8a7c4be15f00e24711b86dc34e1770ab851c24e10705b829b04d816be35e1aeed756b935c5aded6d6b5b599812c066012fd57e0bed5f52f897c2bd75e1aef5640b1e58c2c45616b0a583ac09600afd57caba55c2adf else (if page < 17 then 0x6c835c7783691ae0d501980ca0e607284501f80e584741e60ef13a052c4b22150f4873c0edb73db1ed7f6bb5f4a8fd47a84f423a0fcc9e64d32098dcae65712b4957caae43121690a48424172078d6c6b234f1a48d0c67e3370e7872c38e1ad0cb864c30a175038 else 0x89bc94249f13e8edc0b2056ee36ab3b85dbed2552829396dab6c512b1898c2a37450a280dc277636d9ee0db84a92e09060aa33c97749f34f287c93df9e44f0a774276939c9cd29169fa1ada6286242a0d786ae438216906c9764ac26712e49541e80f290f0850419)) else (if page < 19 then 0xbe4df0ef77767bf45f86fb3768bdadf82fab71ab8c5c5af857b7b61db06d7f7a9bd3de8ef4576cbb4dadad65705b9a5c96e47719b8adbaeda76c2b605afae3770cb665aead3ad5cabfb56d59d193a6e25c92f290b489560a9c54b4a56463a31b18c944450e3c11df else (if page < 20 then 0xd35e8ab49ba1acef67773fd9fdcede82f4159dccfde4372af90ac86655b31790bcaae62b27d8f1c78645b22b8ecc9564a71dd914c1f60f70b986bc12608f0c5806c2de012f0d7aabd45fd2fe5878c38de9afdf861bd2dfbafe77f1bf65faee8793fc455dbeedb76b else 0x5f351419ca4854071370320bd635edcf9c7700a4ee19e9c4d0e83609641cf12d7aab55602433529703ab8d806ab11a5182a64ae436600519f8cf259e2a7c609a2ecacea4b521911cfce44321fa7ed3e63a33b18e6cebe9c31a58d1ce163434d5a69d4069db4e7a6e))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x67fb40cb68b14341854c00e3831bfd53a2a76797473d0e8d7119490de6970cfb518bbf1a6bb9e94671d604f8286bc58b4e65035a606548643542eb0b4d1f22493b332ad6ac5cde80c8caea36088a6c19e2abeb751a350f29f46b22442ad16f1f7401e744507d0486 else 0xdb3ed9b6cbb64db16d876bc03b6438a84516e08aa9b1f451d7823f7006d186c2b3ef2988fec16451eb0f117a494000102d5d687cb1b145e3aaa6f7f65dfd01693556f5dd24939ea3f1c4a863c016bc533c28f74729ec16f1db935f87ac6c9684541288da7ed4741c) else (if page < 24 then 0x49ec5c88820781488a2851a28514986ac34a1a20d0069c3461ac0cf86b434808b043021010208704602349a439d27280a008e15aabdd27693ce067249e8d13a89b44d1eccee67723683b75db6dab6d52d767733bb973493225d47ca3ed9eec65b70db7edb76d5b69 else (if page < 25 then 0x776517c36f0e0bcf1a0447c3976c4b8709f2f45bced2e11c36fa64e064a5c52be049c43df9741b34aa3a829c006333dc749131134c35a8988144a6de2d2d5c77985c6d7dec8694f4bd176ab155d2a6b4476a0688f445a21d10403d1c98e447203891c30080032017 else 0x34e36549a64cf639af2571f3b795fda98afe328b5019b663d6c66deb1c191d47a9095e3566d40c63628d19f449068888516eb23a6dc46e6d60b9fa3cb7a4c1c60b2f948265b6c04ae7cc89d388eebd8406e8f17ac6f8856656adf2266b6dce72a5f741caba8b4b90))) else (if page < 29 then (if page < 27 then 0x501c2b0b151d60de0ca8332f927e2862f290f384b78935f2144f3b19d8a8e2ce27d32936945112ac457894831c518d8d44d8d0e18e9bea06a034fa2c29647cf5608713058f029d03d203f874c50979d9005c3020fb81ccd0052a227c8c2f4dd81757e0d16c2da013 else (if page < 28 then 0x6f3acc6f9566459f4d692028fc2cc038e6aac286d730c243a693b10a7fee052c1011dbed6586699a531389103122f2abc10d512d8855592d9b217a91a2eca7e7fba2e51a4538cd3a1b0e9ef10d2fa9e299235269089aaff6a6f1bd5793ec2e88fd44f6589e5a5068 else 0x1b0342c06b4591412411a60c429d5ce4d6f2db217120428ee800161b15ef282c74055132250b5477b1448610281aa8c4ae7c25481bc854af9c041191855a5a32dc001af3c56f4740063431ad1456418b4eea74d2abaac91da5342a1fad0ce856b049654d6ece9339)) else (if page < 30 then 0xbb85ae4f2b6a45d0119239723cca30098eaca104f8cd116824926b3bf4e96a1ff5a7092a89605936a9b58084db39e526286c616f00900468dafc31e3510b1d53cd78e8a88709b60d47ea7621750735e061460c123dba8d0adc12ce785056cb2f5cd5164d3c0f2f78 else (if page < 31 then 0x276264d3c06b99a8bbc0da81296c473e5894a1b7e8415b762a4c5948826925473a44416ec8a11b5be2c64b78afc56c775ef6f7944aa25aecd02a813bdd60871778baca5315d690bd0c2016ff6a870788e030e8922ca15fa1a42a715963521cd0f4b803095783023 else 0x23146d4409653b6db3d2fa01776ec59244a2c2fb6fa782ee765b3429a18318a1649a0adac449468dd62ac3136c5b6d13f6678f5372b02aabed8a85e9324ee560718148c6008829e30db0febf867853584c9f418a660ba885dab02639fc77966966f15982b5a7068e)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x88084bd54e956034cc7c6be2300a45974e880b0618898ab4647c3629a2df06f8e6e6ad9e344d0d031583241ec697d2195db7d4471b2de668ed1a3194c974cab6abaa1c69470a264b2fd11018805d0364510fba16723d3d987e889344c01c80e155e595278ed782b9 else 0x3af96e46ac94e15ad9ad63e2253b0c3ce934de43e809cd64c20912227d048ea5411d42254fb37a7e6a4228e6ad6aa6b740e948cbafd5df21f910c88d8fccca36716fda306e02df862ea79cc489a3a4dad7116903908d9ea4ce901e0b02ae61f3270b2a14769a4dbf) else (if page < 35 then 0x6e33966a1ea9634c2efcc120bb0295a4d7ce70502f02a2cfc95452629299a00af642afe17b2bee09d9fe1772e3d4f7c9201487ea22a33d90356f95c63e3152f4437c150b189b54c65d3d52cd4b257c3b9be00ab2424c87ba996d3a582d4b58eee997acad208276ac else (if page < 36 then 0xc400e669b239584534d3fcd8b1d42f2c4211b7126214189818d43bad3ead94c46388c770fa16e4f4bd6134b51a1785be2e2557014c4fd18a8ed26173245c532516229acae4e7e96d6381c5e2d27990a644634c443b3b155790d0aa84d322ad75a15cc214a8ab287 else 0x67441e1992ce34b0b3699cebf41198aa1cba61f4079f9712212a665b2ccb341295ed16658a6c59a0d2dc02407640300b8023ebef197bab6d5ca81971cb771db7ad66c1fc66a9710b02b3dd7d8db651008fd9f2b0e2c5b329cdcc6a453592f07298b3f12c3572c1d2))) else (if page < 40 then (if page < 38 then 0x65e2b99edaa4451b5ebdb74a3f28f2978c38e510e7250457a06133e874e84c2133fe091b1487f9c6995e0a4a2bc46332e561e47e119116250847f386b10e2382dd01d017d4927fd04b8bcc2140bc4104a419d4d730bd38c19ba52458311f59b2cd71d4d11685300b else (if page < 39 then 0xdcef397765c6cdd7f10b9add46ead737ba1dcbcde57203a93bd6dec727f903c9ce4f72778efcc0e1df11b985c2ee4270d380bbbae057217921ba0ddef3a918ae4c265ae15606d5126492c5a121d066d91c17104c42652b95d16cbe65ece817167aa65fe28c3b61de else 0xe05f10770fcf5e19f55772bc72deef1ab897d4cdd274539f3c52ddb6de7a9dc76eb273db9abc63e96f55f7b9c59e22ef6f7b5c6fdecef33759c5fe4974a7aa9d05e956e8ba13ca2e3deebb761babde7f373813bc9e95eeff73dba1e2074df907d23dd3ef53779c21)) else (if page < 41 then 0xf34f8bbcc5e31f2178d7c69dc4ec179dbc6fd6bf2cf7a3c55e32f3ff6b3af9d94f1cf7f3c2bd70f0b789bc3fe1cf16f83fc27d7eee67a07ca5dbbecff67bc97e18eef7643afbe5af3875e3b67e22f3af7e3963b7ce8b738f723cfadc06e177d9d1fe8671af7e5c5c else (if page < 42 then 0xf71fe0be2beacf54fc2ff0dea6f96fb4bdf7efcfbbfa5bd41f9cf4ffa87d6beabf56fa8feddfaaf4dfb9bde7f8df497ba7f19f8ef6cfb93ebbeedf75fcdbd65f8ff9a7d07e49f8bf797e17dcbf5bfd37b0ff47ee2f487d53f3df28f4af613bebdebf37795bc29e12 else 0x7ebbe6bf51fa97ce3ef5ea7f78fccfd3bf7bf777aa3d6ff7cf637bbfd8feaafa9fd7bd73e9af617e07dafee8))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x1f904c9a90440b40d210500e01d0d514907e0402040dc0dd0680690ca0e60610280210b90fb03e0cb0a714005706d13614302303116a16c0620cf0390720a40aa05e0f901704a0fc00f04d03d0f50630130020450770460e745704b08f055008 else 0x2750c411b0930c20070750180e00ea0d607f0b307c08c0d41fb23f08a0982d100b06f0111f006c14a01000d05b14400c03c0201db0990591020f309f1110c901200503b0710540500ae01b4a211706e0972e30fd0bb0e40c003805a0d804746a) else (if page < 3 then 0x16623a0880370b808b10710a11424a10413e09a08405c0fe06403307907a0d00b70580e90b23080e202608305f0430fa0f806b4fe0c60af4cc5ac0090740eb07607b05d03a23311c04206511f07d0191370f609b04f1da0ed0ec00a0041a90d3 else (if page < 4 then 0x1f0030a20010be0db0e307302d09d1ae1060c80600411420700f10521d70bc1d812812e09c0a00b003f0322141b301e0df02b0b60ac0c70530a814e1e21e00a103404e0270ab0560d902400602a28b09608013301417f08d07801c0f40bf048 else 0xcc08108908708202902f09e09102c13d0b51130e80250660920d704914b06708e09505109402e1340900cd1311000222e17084776d80bd0a5000)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x720981a5f29a4830445e49e4ed45738c3b2790435ef1d6f332422a6929230ce0f41c525e7fb806ec32749d16780949e4ec705154d064078e0c6603520d30003d334a8827f025f900 else 0x3a0d118724a2b15ac403a54f2977c05ca4ef3492c42664f49c5c2f8945d1caf0586856f25105126b13110cb6a91134002516d3b61e5043b4c1c3e0184628c020818103c50a3de233) else (if page < 3 then 0x60bee04eb23c9c50bb55376363b39a9e4ee54d93e4edc688564ed91249e021693bf5aae62c47dece7442ccb86c2532a210e3e45a3d0b014458a715d1b648bd91c9e4eb251c8a4ac9 else (if page < 4 then 0x93ac0901013a80269f93a2418c22cc9ddd2793c9d0a844b1d95119028b24e467ca964e776fc9c60317d49d9e428a9d46c70400ea4eab0cc9e1526128b4acf36da724e7e939ee4e45 else 0x93ad2392793c9e4f27450824f0c6449e132793ba24f2793c9e4ee993c9e4f2793c9e4f2746c9e4e903ec9e4f272649e4eb78d49caf2793c9e4f2793ae24f275cbd072b59396a4f08))) else (if page < 7 then (if page < 6 then 0x6349e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4e1b938724f2793afe4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793b624f27899946b2793c9e4e610fbc24e23 else 0x93c9e4f2793c9e4f2793c9e4f2770c9e4f2793bd64f2793c9d032793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27) else (if page < 8 then 0x93c9e4f2737c9c7f2793c9e4f2793c9e4e6793c9e4f2793c9e4f2793c9e4f2793b5e4ed693c9e4f272ea1a4eea7649e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else (if page < 9 then 0x3749e4f2793afa4f2793c9e4f2748c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4ee293c9e4f2793c9e4f2793c9e4f2793c9e4e3293c9e4f27 else 0x93c9e4f2793c9e4f2793c9cff2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793ada4f2793c9e4f2793c9e4f27)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2765c9e4f2793c9e4f2793c9e4f27 else 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2724c9e0d2793c9e4f2793c9e4f2793c9e4f2793c9cd72793c9e4f2793c9e4f2793c9e4f2793c9e4f27) else (if page < 13 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4ea693c9e4f2793c9e4f27 else (if page < 14 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27))) else (if page < 18 then (if page < 16 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else (if page < 17 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else 0x93c9e4f2793c9e4f278249e4f2793c9e4f2793c9e4f27939024f2793c9e4f2793c9e4f2793c9e4f2793c9e4f270249e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27)) else (if page < 19 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27939364f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else (if page < 20 then 0x93a764f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4e9a93c9e4f2793c9e4f2793c9e4f27 else 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4e9993c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27) else (if page < 24 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else (if page < 25 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27))) else (if page < 29 then (if page < 27 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else (if page < 28 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f0393c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f0593c9e4f2793c9e4f27)) else (if page < 30 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else (if page < 31 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27) else (if page < 35 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else (if page < 36 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27))) else (if page < 40 then (if page < 38 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else (if page < 39 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9c7b2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27)) else (if page < 41 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else (if page < 42 then 0x93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27 else 0x49e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f27))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x6d01e80b401b5a06d0168096b405a025006ed016809401b5a03d0168097680b4056025948466500a801c00c00520260120022500a803400e00520260120022500a803400e00600290130022500a803400e006002901200229c06e027003e701b809c00f4e037017809f7017809c00f4e029013801f380a404e007a701b80a404f9c06e029013ee029013801e9c05e029013e701780a404f780a404e007dc05e029013d482940520259202900c803401600a004a0229202900c803401400940440049202900c80340160094044004a501a809400b9406a025002e501a80b404ba80b404a005a5014809400b94052025002d280d4052025ca03501480975014809400b4a02d0148097280b4052025b4052025002ea02d0148097c81640720198c026007002000c80580280089902c8064013320590108066640b201900ad9010806402b3205900c805ec8084032017b201900b80562c09602b0078030017009001a2c09602b00d803c01800b804a5c06e017003cb806402e007dc032017003fc032017003c5012805400e006002a01200245012805401a007002a0120024a815402a0059501a805400ba807402a0059500c805400ba806402a005e806402a005,0xdf70dc90d9a0d6b0d3d0d0e0ce00cca0c660c020b9e0b3a0b0b0add0aae0a810a520a2409f509c7099a096b093d091008e308b4085007ec07880759072b06fd06d006a106730644061605e905ba058c055f0532050404a004710442041303e503b60388035a02f6029202630234020701db0177011300e400b500880059002c0000) else (0x4101f80f40737e07f01f80dff80fc06e01ffe03f01b80befc0fe04101fff02080fc03f7e04101f80bff810407e02fbf02080fc06ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b01be082f408203dbd03e80f406bf407a03500efd01e80d405b7a07d02080f7e810407a01dbd02080f405bf408203d016c101e80b403b7a04101e80d7e810407a0358203d01a8076080f406a02dfa03d01d80d7e810407a03bb903c8104073e4082039014f901c80d4053e408203901af901c80dc053e408203901bf901c80dc06b37094cd816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00e006e02600b7701b809c02fdc07e037013fe037013805ff01b80cc04f35094cd016807401e00e006a03200a4d016807401e00e006a02400a7501e80d404bd406a033012f501e80d4067e80d40660259901c807403601a00cc044012e603701a80ce5e1299702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede03f017803ff01780ac01f2d094cb015806c01800b40540240064b015806c01e00c005a02a0064b015806c01e00c005a0240065680f405a00d,0xdaf0d810d520d240cf60cc70c990c6a0c3c0c0d0bdf0bb10b830b550b270af80ac90a9b0a6d0a3e0a1009e109b309850956092808fa08cc089e08700841081307e507b70789075b072d071706b3064f05eb05870559052b04fe04d104bb045703f303c503970369033c02d802aa0294023001cc019e0171015b00f70093002f0000)) else (if page < 3 then (0xfe06f02f813e9c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003a9c0ce037017809e04a023003b7817c09e00fde04f023803f7813c09600fbe04f025803e7812c08e00fde04f025811ef813c096047a685269a141a684de9a129fa06d02e81369806c02e014009a04a0220032980cc02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d0220033340da04d006ed026812c01b7409a04b006cd025811401bb409a04b022e5816c09e04bcb03581340979605b026812f2c09e04d025eb02781340976c09e04d025d242834909bd2426b49094f903481640934806401a00a0049023011001164092045004d9028812408b64092047022e3812408e007c7033812408f8e04f024811e7812408e007ce04f024811e8a125c5024811400b8a04d02481166812408a005ca04d024811682137a084d68212fa084b682129a08466800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c0380180082800c004001040780380180082080fc07a021,0xd4c0d1e0cba0c560bf20b8e0b2a0afc0ace0aa00a720a440a1609e809d209bc09a60990096208fe089a083607d2076e073f071106e306b506870658062905fa05cb059d056f05590543052d051704e904850457042903fb03cc039d036e0340031202fc02cd029e02700242022c0216020001ea01d401be015a00f60092002e0000) else (if page < 4 then (0x3b40e206d016f681c40da04de206d02680b7b40fa071036fd03881b405bf40e206d026f1036819409bf40e206d032fd03681ac09bd207903480a7c81a4092029f207103480a7c81a40ca029f206903380a6c2129b0038010006102f01700a0020e10308164043c206102c8147840c205d02cf081840be059c205f02e8166be153fe05f027807f7c0fe05f02bef817c0ae04fdf02f816c09ffc0be05b027ef81840be04ffe06102f813eba117ae03700c005d02d015009801cae03700f806002e81680a801cae03700f805d02d015009801cfa05d0268077740fa05d02afd02e815409bf40c205d026fd02e816c09b840ba05b026d6422f020790308166b00d803001640ac0540240063640f2059024f902c8124033e40c205900cf90308164093e40b205500cf902c8154093e40c205902af902c815c033e40b2057024f903081640afe40b205702af903b81640afae05902b805fc81d40b2055d502c815408baa05d02c8156a407202d01580a8053021004a9e149a785069e135a784a69e119,0xbfe0bcf0ba00b720b430b150ae70ab90a8b0a5d0a2e0a0009d209a40976096008fc08cd089e086f0840081207fc07ce079f07700741071306e406b606a0063c05d805740546051704e904bb048d045f0449041a03b603870359032b02fd02cf02a102730245021701e901bb018d015e0130010100d2006e00580042002c00160000) else (0xbc8506f2137bc84d6f2129bc8466f00f804001e40ec07403400e3e40f206902cf90348164073020790348167e40f207502cf903a81a40b30207903a8167e40f207702cf903b8164073e40ee06902cc081e40ee059f207703a8167c81dc0ce037fe07903b80dff81e40ee067f207703980dff81e40ee073f503c81d406be40ea06501afa81f40f2075fa07903a80d7e81e40ea065f207503980d7e81e40ea073b88586e214fb88536e2149b88506e2137b884d6e212fb884b6e2129b88466e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3c4102071018f781bc09e02fef03f81bc09ffc0de04f017ff037819c09ffc0de06b027f781c40de04fe206f02780bfbc0fe071037ff03881bc05ffc0e206f027f1037819c09ffc0e206f033f103781ac09f6c07601f00e006d0350190099da06d02680b7b40fa06d016f681f40da04dfa06d02680b7e81b40ca04d,0xb540b3e0b280b120afc0ae60a820a530a2509f609c70999096a093b090d08df08b008820854082607f807ca079c076d073f071006e206b4068606580642062c0616060005ea05d405be05a80592057c05660502049e043a03d603a703780349031b02ed02bf029002620233020501d701a9017b014d00e900ba008b005c002e0000)))) else (if page < 7 then (if page < 6 then (0x16a09904a82175413a09904ace826412a085ce057027811e08a043003b1814c096047022010e006c4052025011808804280120208103c8106040f2071020c081f40f20418103e81e40e30207f03c8106040fe079038c081fc0fa079bf85f6fe179bf85c6fe14fbf8536fe149bf8506fe137bf84befe129bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03b01b80bc03eff03f817c07ffe07f03780fff81dc0be03ffe07703780fff81ec0de03ffe07b03b80fff81ec0ee05ffe07b03b81bffc10207f01fdf42f37d0b8df429f7d0a6df42837d094df42337c07e02000fa07a03a01b00b97c07e02000fa07a03a01b00797c07e02000fa07a03a01700797c07e02000fa07a03601700797c07e02000fa0740360170079f40ea05d01efd03d81d407bf40f6075036fd81fc0f606bfb03f81ec0e7f607d03d80efec0fa07b035fd81fc0fa07bfe07d03d80eff81f40f605bfe07d03d81aff81f40f6073bc85c6f214fbc8536f2149,0xbf90bca0b9b0b6c0b160ac00a6a0a3a0a0b09dc09ad097e094f0920090a08f408de08c808b2089c08860870085a084407e0077c071806b406850656062805fa05cc059e05700542051304fd04e704d104bb04a5048f0479041503b1034d02e902850257022901fb01cc019d016e013f011000e200b4008600580042002c00160000) else (0x2bc15a0ab015f582bc15a0abbb05782b4157d00b805802a414c0a40445c02c01520a60520220051d00b005482981480880147402e01600a90530220051d00b805802a41480880147482e41520a5e9054829c14b6c0ae054029c1440860137302d81500a7051021804d6e0a7043809ebc14e087013f382bc14e087b7057829c04fce0b7057829edc15e0a7043d4829c10e027e7054829c10f6e0a9053809edc1520a7043d782a414e027af054829c10f7a0b50568296e416a0a9052da829410a025ad052821404bca0ad05282179416a0ad052da82b414a085a9052821404bca0a90528216d41520a5042d682a414a025ad054829410b6a0ad0548297801800a104f0270130020de05f028013e096047007b701780a004e825011801cd8050026412c0940440063601700a004c8258128018d805c02801320960440063601700a004c8250110018b904c825c12bae0b704b805f5c12e08700beb82dc12e087d705b827c12fae09f04b821f5c13209700beb82dc132097d704c825c10fae09f04c825e7c132097043ea82d412a015d504a821402baa0b504a82175416a09d04aea827412a085d504c825402baa0b504c82566412a08500aea826412a085,0xde20db30d840d550cff0ca90c530bfd0ba70b780b490af30a9d0a6e0a3f0a1009e109b209830954092508f608c708980869083a080b07dc07ad077e074f072006f106c2069306640635060605b0055a050404ae0458040203ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 8 then (0xc105e827407b820bd05680f7f41820bd056e082f416a0adfd05e82ec16b820bd05d82b7e01800b905b02d0150038f806002e416c0b404c00e3e01800b905b02a0130038f806002e41680a804c00e2e415209901cfc82e4152099c105c8264073f20c105c8267041720a904cfc82e416a099c105c82d4133f20b905b8266e416e0a904ce082e416e099f905c82dc16b720b705a82a6f81700b7059029812c036f605f02e016e0b205300dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f605f02dc1640a604b00dbdc17e0b7053df82e416e037f705f82e416f7e0b905b82cef01700b50590290128034f405e02e016a0b204a00d3d01700b50590290128034f405e02d41640a404a00d3d41720b501adc82d414a035f505c82d414b7a0b905a80d7d417a0b905afa82d41660a5bd05a82cc14b720b705a82cfc81740b40598288124032f305b82cc067e60bb05b82cfcc1760b5059f982dc16a0b3be05802bc1540a604700bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eef05782ac14f7e0af055829fb01780b005682a814808cbc05802b41540a404600b3b01600ad055029011802cec05e02c015a0aa04600b3b01780b0056829011802ced05e82b414bda0ad0558296ec15a0ab015f582ec15a0ab,0xf680f390f0a0edb0eac0e7d0e4e0df80da20d4c0cf60cc70c980c690c3a0c0b0bdc0bad0b7e0b4f0b200af10ac20a6c0a1609c0096a091408be088f08600831080207ac0756070006aa067b064c061d05ee05bf05900561053204dc04ad047e044f042003ca0374031e02c80299026a021401be0168011200bc008d005e002f0000) else (if page < 9 then (0x6f833c1960c7ec06e034019a0ca0620233701a00cd065031011804cec06803341940c40460133b01b80d0066831011804ced066832c18bd00d8068032418c0c40246c03401920c60620220091d00d8068032418c0880247483441920c5e9068832418f920c706282275c18e087023f3835c18e087d7067831c10fae0c9063811f5c1920c7043f3835c1920c7d7067832418faa0c50428117941aa0c5042ea833418a045d5066831410bca0d50668317541920c5022ea832418a085e506a832418b0006082f81780b80580282000c105f02f01600a00204001820be05c02c01400408003041780b805802800810106082e4083820b90588106020c105c82c70417a0b9020c041820bd05cc041820bf020e082fc17204180830417e0b9c105f82f4173fc0c005f82e816c09e01f5f82bc13e03fff05f82bc13f7e0b704f80fefc16e0af01fff82fc16e0afbf05b82bc13ffe0bf05d80fefc1760af01fff82fc1760afbf05d82dc15ffe0c105f80fffc1820bf057e082fc16e0afff06082fc177f80c005e82e816809c01e7e030017a0ba0560270079fa0bd05680f7f417a0b501efe82f416a09dbd05a82b407bfa0bd05a82b6f416a0ad04efe830417a03d,0xdeb0dbc0d660d100cba0c640c350bdf0b890b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e5078e073706e006890659062a05fa05cb059b056b053c050c04dd04870458042903fa03cb039c036d033e030f02e002b102820253022401f5019f0149011a00eb00bc008d005e002f0000) else (0x3841be0dd050f0837c1ba0d18083fc1c20dfff06f835c0bffe0df06b827f7c1ae0cf04fff837c1ae0cfff06f836c1affe0e106f817ffc1c20df04ff0837c19e09fe106f835c0bfc20df06b827ffc1c20df06bf0837c1ae0cfff070837c1b7c20df06d835ff01ba0da06a033013805cdd06a82740bbfa0dd06a8177f41ba0d504eee835419a09dfd06e835419bfa0e106e8177f41c20dd04ef083741aa05de106e835413bfa0e106e8357841ba0d5066fe83841ba0dbe106e836c1abc20d904c8167641aa09902cfb03781b00d706903180adbc0d806b834818c09602b7b03781b00d706902580adec0d806b834818c09602b7b03781b00d706302580adbe0d704b815fdc1be0d704bef835c18e097f706f835c18fee0d7069825f5c1a60c702beb834c18e097f706b834c18fbe0d7069825f7c1ae0d3063fa03701b00d506903100a9b80d806a834818809402a7a03701b00d506902500a9e80d806a834818809402a7a03701b00d506202500a9ea0d50628257d41ba0d5062fa83541a6095d5069831412bea0d50698317741aa0d304aee83541a60c5d706a834c0a7e60d706a834f6c1ae0d5069e7832c18e08f,0xd6e0d3f0d100ce00cb10c820c530c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4e09f809c9099a096b093c090d08de08af08800851082207f307c407950766073706e1068b063505df0589055a052b04fc04cd049e046f0440041103e203b3035d030702b1025b020501d601a701780149011a00eb00bc008d005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x1ea0f306a82d6000f107703b01a00b00384001e20ee07403401600708003c41d80e806802c00e1e20e905881c6020f107481c6020f107482c7c41da0e9038c041e20ed074f883bc1d20718083c41de0e9f107783b41d3fc0f007783a81cc0ce05777833c15e06fff07782bc0dffe0ef06781bffc1de0e7057ff83bc1d60afff07783ac19fe20ef05781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833fc41de0e7057f883bc1d60affc07803b41d40e406601b3f01da0ea072033015806ced06682b40dbfa0ed06682b7f41da0e5056f883b415a06df107683340dbe20ed06682b7f41e20ed056fe83c41da0cdf1076839415bfa0f10768397f41da0eb056fe83b41d60cdf107683ac15be20ed0758337f41e20ed075fd03b81d80eb06502a80d5f00f007483981c80c80347c03c01d20e607202a00d1f00e907303901900a8034748324152069f907883a4153f20f10748327a41ca0c9054fc83a41ca0c9f10748394153e20e90728327a41ce0c9054fc83a41ce0c9f1074839c153e20e90738327d01d80e80728310148064e106f03701b00d00500182000e106f03601a00a00304001c20dc06c03401400608083841ba0618083841ba0a1,0xded0dbe0d670d100cb90c8a0c5a0c2a0bfb0bcb0b9c0b6c0b3d0ae70ab80a890a5a0a2b09fc09cd099e096f0940091108e208b30884082e07d807a9077a074b071c06ed06be068f06600631060205d305a405750546051704c1046b041503bf039003610332030302d402a502760247021801e901ba0164010e00b7006000300000) else (0x2020f90708306020fd0708306020fd0788306020fd0788386020fd07c8386020ff0708306020ff0788306020ff0788386020ff07e8306020ff07e8386020ff07e83c6020ff07e83e6000ff07d03d81dc0de05f4001fe0fa07b03b81bc07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fdfe0fb077837e020ff06f82fe020ff077837e020ff07b82fe020ff07d82fe000fd07d03d01d80dc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807c8083f417a07d8083f41ba0bd8083f41da07d8083f41da0dd8083f41ea07d8083f41ea0bd8083f41ea0ed8083f41f60bd8083fc1fa0fbfc07d83c81d40da05d01ebf81f60f2075036817407aff07d82ec0f7fe0fd07d836ffc1fa0fb075ff83f41f60f3f907482e40f30107c82e40f30107c83a40f3f20f505c81e7e41ea0e903cfc83dc172079f706b82dc0efee0e706b82dffc1ee0d703bff83dc1ae0b7ff07b839c1afee0f306b82dffc1ee0f306bfc83dc1e60d7fc07c03d41e40e405a01d3d41aa0b503afa83941aa0b5fd07a83540ebfa0f506a82d7f41ea0e506afc83d41aa0b5,0xe060dd60da60d760d460d160ce60cb60c860c560c260bf60bc60b6f0b180ac10a6a0a1309bd098e095e092e08fe08ce0877082007c90773071c06ec06bc068c065c062c05fc05cc059c056c051604c0049104620433040403d503a503750346031702e802b9028a025b022c01fd01ce019f0170011a00eb00bc008d005e002f0000)) else (if page < 13 then (0xf481a3c2060ef837bbe05eee8373ba05cec8363ae056ea8153a60d2e9814b9e0cee683339a04ce5832b920c8e481238e0c6e3811b8a0c4e28113820c0e081037e0bedf80fb7a0bcde80f372038db82db6e036da82d36a034d982cb66032d782bb5e02ed682b35a02cd582ab5602ad482a352028d3829b4e026d282934a024cc826332018cb825b2e016ca82532a0148003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e6072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e207003781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301948083f81f80f807803001010107f03f01f00e00600202020fe07c03c01c00c00404041f80f807803801800808083c41c20818083c41c20c1,0x120411ee11d811c211ac11961180116a1154113e1128111210fc10e610d010ba10a4108e10781062104c10361020100a0ff40fde0fc80fb20f9c0f860f700f5a0f440f2e0f180f020eec0ed60ec00eaa0e940e7e0e680e520e3c0e260e100dfa0de40dce0db80da20d8c0b94099c07a405ac03b401bc0165010e00b7006000300000) else (if page < 14 then (0x5600b002750028009cc024c03130018009ff01f8017f808b03e7e01f0017e008b0387801c0017c008b030700180017ac08b02b6b0158017a808b02a6a01500179c08b0276701380179808b0266601300179008b0246401200178008b0205b022c06d6c036005da022c06968034005d7022c05d5802c005d4022c05150028005cc022c03130018005c9822ffc1fa0f103f81f40e3fe0f107081fc0e2061fb078832c0f6071025ff83e418207f03c8107bc1820b7037810406fe20e105381c40c2027f906f82640f205f00cfc83041320790208067c41820990388104033be0c104c817c082019f905f82640f203f00cfc82f413207901e80670415209902080a4033008203fe0feff81fbfa0fcfe81f3f60fafd81ebf20f8fb83dbee076fa83d3ea074f883c3e2070f783bbde06ef683b3da06c,0x997097509530931090f08ed08cb08a9088708650843082107ff07dd07bb0799077707550733071106ef06cd06ab0689066706450623060105df05bd059b05790557054204f904b00467041e03d5038c034302fa02b10268021f01d6018d01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xfe05401f8051f80a803e00a3c01500700147002a00c0028d60540158051a80a802a00a33815004e0146602a0098028c80540120051500430146002a0080028b605400d8051680a801a00a2b815002e0145602a0058028fe03f008ff00f8023f0038008f800c0023d602b008f500a8023ce027008f20090023b601b008ed0068023ac016008ea0050023fe04c01f8031f809803e0063c013007000c7002600c0018d404c01500319c09802700633013004c00c6402600900189802180630013004000c5b026006c018b404c00d00315c0980170062b013002c00c540260050018a304c006260046018fe04981fbf80fc013fc03e004fc00e0013e00498183800c0013d6049815b580ac013d40498153500a8013ce027004f30098013c8049812320090013c00498102d8126036b601b004ed0126034b401a004eb812602e,0x9ec09bd098e095f0930090108d208a308740845082307f407c5079607670738071606f406d206b0068e066c064a0628060605e405c205a005710542051304e404b5048604570428040603d703a80379034a031b02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)))) else (if page < 18 then (if page < 16 then (0x3f00f8043f0038010f800c0043d602b010f500a8043ce027010f20090043fe06001f8081f80c003e0103c01800700207003000c0040d60600158081a80c002a01033818004e020660300098040fe05b01f806df80b603e00dbc016c07001b7002d80c0036d605b015806da80b602a00db3816c04e01b6602d8098036c805b012006d6c04301b6002d8080036fe05a01f8069f80b403e00d3c016807001a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034c805a01200696804301a6002d0080034b605a00d8069fc0ae03f00bbf015c07c0177802b80e002ee0057018005dac0ae02b00bb5015c0540176702b809c02ecc057013005d900ae02400bb0015c0400175b02b806c02eb405700d005dfc0ac03f00b3f015807c0167802b00e002ce00560180059ac0ac02b00b3501580540166702b009c02ccc0560130059900ac02400b2b008602cc005601000596c0ac01b00b2d01580340165702b005c02c,0xb3e0b1c0afa0ad80ab60a940a720a500a2109f209c3099409650936090708d808a9087a084b081c07ed07be078f07600731070f06e006b106820653062405f505c6059705680539051704e804b9048a045b042c03fd03ce039f03700341031202e302b402850256022701f801c9019a016b013c010d00de00bc008d005e002f0000) else (if page < 17 then (0x4d0068016d00680165802e2401324052009a403200992009002d2009002c9004801e9004801e3809c00f3805c00f1c0120078a025002c500a8016500a80161c00f0a005860078c00f3003d801f8017811bbefd179ed3164ebe15a7f81f807e03e7f03c00fc070fc07801f00e1fc0e003f0183f01c007c0307803800e0060fe06b01f80adf80d603e015bc01ac07002b7003580c0056fe06a01f80a9f80d403e0153c01a807002a7003500c0054d606a01580a9fc0ce03f013bf019c07c0277803380e004ee0067018009dac0ce02b013b5019c0540277f03300fc04cfc06601f0099e00cc0380133801980600266b03300ac04cd406601500999c0cc0270133f819007e0247e03200f8048f006401c0091c00c80300123581900560246a03200a8048ce0640138091980c80260123f80fc043,0x99309720952093e0929090808e808c708a70886086608450825080407e307c207a2078d077807640751073f072e071e070606ee06d606be068f06600631060205d305a405750546051704e804b9048a045b042c03fd03ce039f03700341031202e302b402850256022701f801c9019a016b013c010d00de00af0080005100220000) else (0x14409a049e2051027e1028813e8813c0934409e04d8e0438a043f603f01dfe03b019fb01e80eff01e80ef88104063c406202982031014f101880b6080c405b880b4053c406202f82031017e202f014ce02394047040420198202100ec201d00cc1010807e100f8067f00f803ff00f805fd00e8037d00e80576c0b77603b9f00fce8076d807fb00fdb00ef601df80773009dc0275009e88146c406342021a2031a2021c4043880261004d1006e200d8401b8803e1007c7803e780bc01f3c03e00f9e00f003de00f003c68036680b401b3403a00d,0x699067806570636061505f405e005cc05ab058b056a054a0529050804e704c604a50485046404430423041003fd03dc03bb039b037a035a033a031a02fa02da02c502b0029b02860272025f024b023802260213020101ef01da01c501b0019c018801750162014f013b01280115010200ef00da00b9009800770057004200210000))) else (if page < 19 then (0x1a208db1046d0823634113a208fb1047d0823e3c1131e08dcf057823ebc13e08fcf047821ebc11e0879f047821f3415a08dad04e82373411a085ad04682167411a085cb045d5822e3c1171a08bc90548226a4132089c904482166411208599044821f1c14e087c704b821e9c12e087c7047821e5c11e087c505282169412a085c504682169411a0859504682164c10f1608793042c582161c10bdc0e6033f6077039f503980cf5812c057ec0d604bf606d035e7023809fb819c04f9408a025da065012f981cfac0d7ce067e5032fb02d812ef816c097740b604be2061028f102881278814409b840a204d,0x751073c0727071206fd06e806d306be06a9069406720650062e060c05ea05c805a6058405620540052b0516050104ec04ca04a8048604640442042003fe03dc03ba0398037603540332031002ee02d902c402af029a0285026402430222020101e001bf019e017d015c013b0126011100fc00e700c600a500840063004200210000) else (if page < 20 then (0x1d60e5df06d834fec1ba0dbf10708347c41a20c9e10688327c41a20cde106883374419a0c9f1068833f841a20cfd106783274419e0cdfb05d82afec1760b3bb05982aefc1760abbf05d82cfec17a0bbbd05d82aef41760b3bf05e82efc41820b1f105882a7041620a9f105882b7041620adb105682a7c41620afc105882bec415e0a9b105782b784142099c105082678414209de1050827f7c13e097bf04f825f7417a09dbd04e82577414209da104e82576817409e04e0248115b608bbb045ed824eec127b609fbb04fcf822e7c1277609d9d045ce824f4c1276609397049ca824f401600a00470230111a20b1d1050e88226c411342089,0x7bd07a8078607640742072006fe06dc06ba0698067606540632061005ee05cc05aa0588056605440522050004de04bc049a047804560434041203f003ce03ac038a036803460324030202e002be029c027a0258023601ed01d801c301ae01990184016f015a01450130011b010600f100dc00c700b200690054003f002a00150000) else (0x47821c09c02efd07083601aa0d006082800c1fc0f004001fc0ec07103701a00bc05001f00c3f819c08003f81d80dc05e028013c08c03e0075c418008002080f80700300104c81e60b703900e806c033011004b1815e0a604b022010e006b1054810005df20e105c026412c08800c7f83f41f60e6072021ffc1700b7059029812c036f007002040f2041a80430210051300860420062d810c08401b640218108048d806a830416a0a004c8220031fc0b604001fc0ec05e02780e006e02f014805afc0fe05f82000fe076037017806ffa0f406d83601ae0d504a0153fc1e20ec0740340160070fd07883b81d00d005801c2500a803400e006a0300148017fc1ec0db06c035c1aa09602b6e03601aa0d206202d40a97807c03dc1ae0b704001e40e806801c6c03541700b50500264110018d805b82801320940440062500a803400e006002f014801ff41e20e106c03541a00a00307c83c41dc0e106802c0152070fc06002e81680b005682a814809c04601f40820350166c035416e0b5050026412c018e406a0330190084022009002800c004b803c010007f03881a009e030b803c010007d03881a009a030fd05802b41540a404600b2000f1076034016007903480a6820a803400e00600290120023ec1e60d3f507982cfec1ea0f3f707a83cfec1d60abfb075832fbc1d60abed07582afec1da0ebef07683afdc1ce0a7ef073831fa41ce0a7e9073831fbc1d20e7f50728297b41ca0a5ed0728317a41ca0a5f50748397b41d20e5f3075f9839fac1cfe60e5,0x119311641101106a0fd30f6f0efe0ea80e790e230dda0d840d480d190cea0cbb0c8c0c290b920b210abe0a680a1209ae094b08f50877081407be075a06f7069405e30580050404a0043c03e60382031e02fc02da02b80296027402520230020e01ec01ca01a8018601640142012000fe00dc00ba009800760054003f002a00150000)))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then (0xb803c010007103581a00a0030b803c00fe07103601a00a0030f906b82e0140099044006002ff80f007203301780b0056829011806c0166c03541700a004c822010a018a603300f606c02e013409204201d008804201e00e0048014006b404201d008803c01c009002800c004fe07d03d81980c804201100780380120057203501980c805a02100e804401e00e0048015e20ee07403841820b00387002600f2059024c001fe0f3077036c1ae07ea0030010004101f00f00717e07883bc1be0af04001fc0ec05e01f7f83c41c20d806b82800c1d00d806b833c1920880244a013208903400e00600290137e83681820bd04f02481157c07e02000fa07402e013408202d8003e41820be0580264081580a803e81a009a03c01c00d405a0290044001820bb05c02c0140040f606f036c1b00d706a83180adf40de06e036c1a40ca9a02d00ee07401f80f007003701a8092df164c13c09c00f0072a00d005001c00c005202401000380180089481400600200070030011b40c105f82dc1380920455a02a00e806801e00e006a0300148090028008d604302100ade00ae04001c40dc06801f00bc04c009ae043021005de008604201c33810c0840277002181080608003f41f40f407803a81c80bc05601f3fc1b00d7069031812c056f007683a81c80cc0564d816c07603a80f807a03801b80d404d0006a83241400980300174031fa0cd05e02c015a0a40164001fa0fa07a03c41aa0cd03e6e03601aa0d206201e40ea05401ae7832414c096044021c00da808604201533010c08402654c0e406a0330190084022b40430210069f80c005a00f403bfa0f807a03c01d80e006e030017808003e68033415a0a90500238111fa0f107083601aa0a003060027010005c02080f0070030010007402800cc004302100815808604200b26607203501980c80420117e83ac1780b0056829011802cff06d030417e09c049022b401600a004582228209c02e00f004001d00a0033a01aa0d00648318110048a6033015006c02e01400880280067f033810007f03b01c40bc050027811807c00e,0x17d0176c170816a5161b15b814ec147013e7135112fb12bf126812111193113d10e71083102d0fbc0f650edb0e840e210dd80d5a0d0e0c840c2d0bd70b400b110a940a650a360a0709d8095a090408bb083d07d90783071f06af0659062a05fb05a40575053904af04590403036c033d030e02b7025401fe01c2015e010800970000) else (0x31117ef1017e70f17df0817a6fc1746fb173ed215f6b402181080060025c01e007f03881a00a0041017d040a004f01800bc04000c0045040a00300100038018008ff07b02e016e0a604b00fc06d0007f83c41d80cf05801c3f819c08003f81d80bc050027811807c02fa781400600200070030011b40bf05b82bc13c09c049022a800c004001fc08203801780828a04201100480140060024b015807d02680f006002d0125f02ec1600af056829811c02ea0030010004101c00d405a020e405a02a014a0a204200d4053f80c004001f40f206c02e010406a0300104581ae0b702b00d803c017009001b9815c0a8053828810c02f014ff83b816e0b005782a411c02e9402a00e204901c00a40492906701b80bc050027811801d2805401a007003501680a40114c06601b00b805b028013c09a00cfc07603001680b0056829013808c01e00b3e80fc07b03901a80cc06402d0108074022fd81fc0fbf80b404001f40e806c02e00f00700350120053b01b80cd0650310099cc0b6054029c14408601b80a6e00f004001c40d806802801076815e0ad055827813809204550018007d02080f80700300104b815c07102780f805e026ee05f02f01600af05682a814802e0166d03541740b504f025412408aee06f033c1940c60277f83f41b60d706a832a800c004001f40820380168083a01b00c906303100912805401a007003701780a401115021008802400a0030013681820bf057827012408ab801fc0fa07103701a00a004d0184001c20de06e03600c1e20e106f0360182060dd06a81840bb2e08700c805f25188417403af507983781b00d7063015ba01c20d506803241100850247603841aa0d0066823010a04cec05d82c015a0a404600b2d013009504902340293405a01f40f203c01a80a4048014d5064829012808c0440217341920a404a022010bde0e005781c40de060,0x1572155a1542152a151214fa14e214ca148b142713c3136c130912b2122811d1116e110a10b3104f0fec0f880f250e9b0e2a0dc70d640d0d0ca90c450bd40b4a0ac00a9d0a0609bd095a08f60893082f07d8075b06f806af0666060205b9055504fe04a8043703ed03a403750346031402be025b01f801a2015900e8009200490000)) else (if page < 24 then (0x12907301d80dc068033811804d4d06d01e80bc05c02d81480951904f017807c02000f805801d0805002200c004802000a0038018008002dc40a003001000380180089b814006002000700300114d02800c004000e006002232050018008001c00c0045f40a00300100038018008b8821808c02600b0038010007a4821808c02600b003801000797821808c02600b003801000794821808c02600b0038010007a7821808c02600b00380100079b821808c02600b0038010007bc821808c02600b00380100078c821808c02600b0038010007be821808c02600b0038010007a0821808c02600b0038010007b8821008802400a0030010005a4821008802400a00300100059a821008802400a003001000594821008802400a0030010005a6821008802400a0030010005bc821008802400a0030010005bf821008802400a0030010005b2856904c0248030012af80920450048015648ad2092009592045021810800a0030012b4022810800a0025680450218014006e860f203970307503981c806a0330193a11c0c1cc0e403301932618841740b601d00db26188c16c036ba05a5051027804401ebd05bf051008af316f4144022ba05a7051008ade169c13c01eb7859304e0072d315f413801cb2457d04c006326188c17403ac9061f05d00eb1217ec168034c445f905a00d2fd174415802cddc6c506d016b6383680b5a7c1a8054d3e0ce02769c3398320091c08dda0e00306ef0700183b583f80fddac1f807cd8c69fd8869dd3c677c94623c90621,0x1179111510b1104d0fc30f6c0f150ebe0e670e100dac0d480ce40c800c1c0bb80b540af00a8c0a2809c4096008fc0898083407d0076c072006e106af0656061705d805b3055a050e04c204900444041203e003ae037c034a031802e602b402820250021e01ec01ba01950170014b011900e700c2009d007800600048003000180000) else (if page < 25 then (0x17c07e037410007d03a01c409a03ce106d83601ae0d506802800c11804c00e006e02000c8050010007f807803901b00d006483101500880340123841be0d706082f416a0920456c030416a0a004c822010a0189402a00d003801b80c0052007fa07203501980c805a02100f406a02200f0048015e80da06082e016a0a404f025012408a01a7e02d816807903a80dbf016807903a804efc0fe04001fc0fa07603701ac07dc20dd06a830417e0af049022be01e00e907302a014a068e006a8324118088042818006802d01480975c1920b70530238110087b803c010007f03881a00a002fd7063029813e088043801bf41e80db06c035c1aa0c402a7e83d01b00d5062027410a054b882100880350148050018008002ec035c19e0c90620220091fa0c105f02e01600a002070023410a0710368183601700b7050026411008700c7002d414a0600148096900c804d02100d004a0220090034014006fa05d026810807402200f007002400a0030013801b00d706082dc11006000c64831815e0a904b021e9c0ce03f81dc0dc050027811807e00ed806a83341920c60440122000c105c02d41600af05682a411004001600a3541920b50520230110085ee06082ec1600af056823805d0007f83841b80d704c8183e81e40be05e02ec16c0b4055028812403701afe83b016a0b005682a411802cec05802b414808c02080f406a02cfd070837417409e049022a980cc03601700a004d02200b7f010c08403e7f021810807ea704200a004f520a7042009e6412e08400bfa82d40f2075808304102079f107481a664112048fd07681b6da07203501980c80420115640e406a0330190084022a281c80d406603201080452503901a80cc064021008a300b404c01d00b003c01c0090034014004bd816807401e00e00480155d02d00e803c01c009002ab205a01d007803801200549c0b403a00f007002400a8a816807401e00e00480155d021008802400a003001266042011004801400600245c084022009002800c004,0x17011690162d15bc153214cf146c1408136512db1292125611e51182112c10a2104c0fe80f920f2f0ecc0e5b0e050daf0d660d030cba0c300b9a0b370aee0a700a1a0982092c08c9087207db0778070806b2064e061f05f005c1059205630534050404e204c0049e044703f00399034202b80261020a01b3015c010500ae00570000) else (0x36016e0a9050026410e018f405e02dc16a0a404a00d2df15a413c09c04900780380129a04c81680b203a01c807803a01c00d806a02200a004afc0fe04001fc0ec07102f00dc05ffc0ee06002d81600af053027811c07f01b80ba980cc03881700a004d02200b73b83680b5e80dc06c03541920b50428153541920ad05482501100859b02fc16c07601c00dc05e02600b4a015a0a504281a007003001480231015a0a904a0230110085fc06602600e206d00c7e0358198071036815b401920b0056828011c085d980dc06b7e07f037c10007f03b013c06e02fa703380fe05e028013c08c02f8003f41c20db06c035c0c1f80ce06601c40da04ee106f833c17409c049022bb01780b0056822c059c20df03f817efc0fe04001fc0ec05e02780dc05fc80ac054029410e02d014dc01e007f03c81c40d004f01853819c07f028013c0940460075c01e00d406702000fe07103401500614503901a80c8042014809c044007be03f010007d03c81b00b8035016f703841ae0cf064823809d7807c02000fe07d03c81a006e035ec07083541a00cd0428133541920b5056822010b7007802000fa071034014005b0007083701b60d806b8182f00f805c82000f2076034015406bae0c9053023810e03600c6b030417205601b0063041720ae01a00b8031dc0d6068032818c08e02b013bd01c20d806a831016a09d02a7f03c01cc0ce05f02c015e0a604701fc0e202efc07802040fe079fe07c03981bc0d806b831816c09603b015af00f804001e40e806802b80e2d414a08604200a404bc20d505e02d414009d0465101aa08503201500900450214001fa0e106f03601aa060dc05e028013a0940465e01f00b903f81f40f207603400d6c90248114086009002800df80f807203701b00d506202d012807402a5e01f00b904001f40f207603400d7401600a004a822010a00fbc03e010007f03c81d00d003701ade01f008003c81d80e806800cde01f008003e81e40ec06801a80a7f81f00f7079039816c07f01bfa03841b80d806b83541a00a004b82500c0054e106e03601ae0d006782800c14c06e83300fa06c028013408802d,0x1856180017aa174416921621158a15261501149e144813d71366131012c7127e122812051194113010d91090103a0ff10fc20f510efb0e970e330db50d440cd30c7d0c0c0bb60b6d0b090ab20a4109eb09a2095908f6089307fc07c0073606d20689063305cf0578052f04be046503db036a031402a3023f01ce016b00d400710000)))) else (if page < 29 then (if page < 27 then (0x2dc16a0ad0548298110028d705b82bc14c088043811e6c0b603f81e408203801b809802d64c19804cb8821809e04901b80a402c008003ca016e0af05381a00700300148022d810c07602300f8070037013005801c008003c001fa0e106c035c1aa0c105c02481140600204001820be05a82c0140040f807803a41c80c8053025811c08804381a000df40f607a03cc1a40b2bf03f810007f03b01b80b603ea704200dc04fcc0ae054029c144086014801e000e106c03401820b8058028012408a0300103fc1c20d80678304140060bf4593051027004401cbcc593051027004401cfd070836c1b00d70608183f81e007f03e81d80e206802f013c07c0308003681820b8058028013c09504902280817007801fc0f207102780c0053fa0f407403941880ad0520193e41e20d80648310110048d405a01f40f2075fe07e03ec1b40ba03d7202a00fa06c034019409a04901c00d4060029ec06d834019a0c40460132500a803400dc06a02f0148022b4022809200a004d48224031d20c803881a4091fa0e1066831015a04c8003681820bc05782801380920450102b4022805200a004d6804500640140098003841b00d506682800c12c07e83201820bd0388134090035014f802b010007d03881a00a00410168090019fe0f1074033c182070e906402a40d2048ee05802bc1540a604380ba8008002080f80700350180077c41ce0e106082e015208803800a2fd169c14409e011007a500a803400d406002900c8016b404b019a0ac04682280d803c01800b405200ab882700fa04d01e008003a014bf03f80fe07d03b01b80bc03ea603300fa06c02d814009a04400670035c1920a6047022010e06001b4a015006801b80c0052019003eb832416e0af044021fd81bc0d806b832416e08702b568045002800c004bc05a02c015a0aa054028812a08c01a80b00530007e83841b00d706803041600af04902280c004096032017a0a905282140e204d0244a015006801b80bc052019c605b825811c088043809c00d0006082e016e0af0500102000e106c035c19e0a00305301c80d4066032010806c028013808800d7c07e02000fe07d03a01c40d80660320170084022009002800c004,0x190e18b8186217f117cc175b16ea165315bb156414cd1484142013f1138e12f612a01254120811b21128109d10390fd60f800f440efb0e640e0e0daa0d6b0d490d0d0cc40c460c070bc80b710af30a690a2009e4098e092a08ba086e080a0770070c06a8063705c70563051a04b7047803e1033c02cb0274021101ba016300d90000) else (if page < 28 then (0x1b80d806a831012807903a815006bfa0da05802bc15a0a404f027012408c04500b3fc1bc0af050027c12c08e8003fc1f40f606f02bc0fdfa0bb05802bc15a0a404600b3d81e60de06b83541920c602b5e02800f806002000f2076034010407c03801a8096f00f804001fc0f206801b80d4066025bc050026c0f806002d810007f03c81d80d004101f00e006e03500b6402100d0049023011006202400a0017d81bc0d806b834814209f02b7f82c015e0aa053023805d40060020008203b01c00dc06bfe0f105b82c015e0a604700bb6c1ae0cf066823810e04ee106b82641280880438062000fd07a03b01b80bb03e7402dc1600a90520220051ae0cf05b82a4110087cd064831410c054c802400480140060026b833c16e0a6047022010fd80bc05a82c015a0850164041fa0f104c0184031ec0de06b835418c09602b78833c17c0af05300ba9c0ce03f81dc0bc050027811807e00e9403c41d20c901c00c00520260046b832411c08701b00bc05202700c7e83b01600ad052023007a02ce0060026004364c190048f106c03241880a904401238183c00e1a20c4052025010b0007f83d81dc0de06d833c18c07e0277802641120709401e409203701780a4049ba0d405a025412408400a50018007f03881040700370180083fc1e20e106c033c140060ff07e83841ae0d505001828204f02480c005e0200060022800c003c818408203e01c00c2000e106f03601aa0d005d027812408a03056809402a014a08a03400e006e030014802bfc1fa0fb04f027012408acc02600c6000f907883941a00b005681c3141680a8052828806a029cc05b01fc0f20770266b835414009904a022010e018cc05c02200f20590260126000f107702c015e0ad05302340e002e8003c41d60d005802bc15a070cc04c82240990007083601a00c105c82c015e0ad052028012408f04602280c00400164001de0c105e02c015e0a004781038419e0b00578264118088f907083041780b80580102e016e0b505682a41100870144001fa0fa076035417807cf306e03601aa0c404a01535415a0a904c822010a045,0x1801179116fa16a4164d15ea158714e21464138b130e12ab125511f1118e113810e2108b10350fec0fb00f670f110ebb0e710e1b0dd20d540ce30c730c100be10bbc0b660b410b050a870a580a0109ab093a08e4088e082a07c6073b06ae0658063605d2057c053304d0047a03fc039803690283021201bc0166010300ac00560000) else (0x1800490200026e00fd07683341000710340140061800400030013e41e20e106a8334140060ce03701780a004f02300c004000e0060023001520a502000d404b4c06601f40d605c0278134063fe0eb05f02c015e0ad04700bb84146059a30300166800c004001f408203e01c00b6800c004001f408203e01b80d6d815007f03c81a007003701780a402c008a0040417a08003e81040700300107e83e41c20de06c03540c1fc08003f81d80dc05e02080f807803801800830013008002080f8070030010006402c0140047f03c010007f03b01c40d005e028010406002ffd06d02f415a09e049022ae209801c008003201600a0023f818008003f81d80dc05e02080f80700300107e83c41c20d804e8183e41b00d00648318152048ec05e02b41540a40165041f808003e81e80d805c01e4d016807d03a00e006a02d0120052500a801c00d405a0290130023300d805c028013408803001000380180088003f41e20e806682c00e1d00d706a834019e0c90620123841ba07d02eec035414009904b0220030015e406a033019009e04d025810807402200f007002400a9602d015807401e00e006002e012005001b781ae0be050027c13208e9402d015007401e00e006002a0120050012500a803c81a006e02f0148023901a80cc04d0248114084022009002800de80db06c035418809402a7a03601aa0c405e82740a92c056021008803c01800b80480140060024001820b805b828010c08402000ba8205002680c005a0200070023fc1fa0e106e036019e060e405401f40e406c03501a00cc04d024810807003501800a404401200500180097007f83bc19e08003881a00a0030f807a03001780b5054029013009401c00d3fc1fa0e106f034019a0a00305801c008003f81840b804f0107883bc1800a803f00c6000f107403341600ad038780300082031e106682c015a0a00470223fc1c20cf06302bc09de00c90600104063f80f807803841b80d806b83401800a00400183f019808003e81d00d805c028013408803c0067083601ae0d506802e815e09c049023c114060fc07c03c01c20dc06c03401800a00400183f01e00e406602f01600ad05202300fa04d0167983701b00d506902d4128054ff07983781ae0d506483180adfe0fd07b03b81bc0be03f7b03781b00d706a831817409c04c8248114056,0x1a951a6619f519c6197018e6189d183917d617b41792172e16ca164015cf157914e2144b13b4135e12fa1263121a11c4117b111710a610420fb80f610efe0ecf0e6c0dbc0d320cdc0c520bee0b650b0f0ab90a2f09be095a090408050794070a06a7064305fa05a30574051e04d504990402036b02d4024a01b3015000ed00970000))) else (if page < 30 then (0x3401820b0051026412408e046022b5419a0b50548288114085b4e0a80510168074028011007b5419a0a404a022010b7c07e02000fa07a03a017005b2e05682ac0dc03e01800bc04c00eec06a834019a0ca0460133b81ae0d0067832811c04efa079835c1aa0d205b82d4165ae0b702b010806c02200f005c01400600251024c11405a01d0078039320890147402e016e0b505802a41440920450220051c20d806b834819e0c604b015bf41d80b505802b414808c01653819c06102d814009e04d023003bf41f00f406002d41500a404c025007a03801a7e83841820b80568102e00f004001c40dc06c03453819c06e02f014009e017003f602f015a0a404780b2500a8034010406e029003ff83c41c20d704c8182480b505481900680280128088009c20d505a82a4132018e106b82dc15209900c5a027812408e04201d008803c01c00900280097906002000fa04101f00dc06bfc0fc04001fc0fa07a03b01d00dc06c02f0173f417e0b805802bc15a0a9052023011002c01453819c06e02f01640a004f02480264c08403300d8050027011001bf81c80de06402781080440120050018009c80d4064027812408e04201100480140060027e83841b00cd0608182000ff06082e015e0a002043021001700070835419a0990307c03c01d20c80545c41f80c105e82000fa07403601730417a07d01ed840a004f01800bc04000c0046ee2be836814409e04e024811405a01100780380120055ce2d2fa41e3ed07ef883601920c60548220091fc08f04381f80e206fb2457d070835417009904b0220031ae0a604c8238110087023801a500a803c81240820290120022500a803c81a006a0300148017b51c0e900d7063821c0d00500248110011fa0d5056828013a085fd06c03541a40c404a0153c01520a504281c008203dad00c605b82bc13208a044002800d3605b01fc0ec03b01c00dc06a016f007002040fa079f807801f40f207603881a00a003501680a7fc1e60e106c035c1a409602b4c0110070024010006402c014006002000b8a0c0042812408a040,0x179e172e16d81672162915c5155414fe14a8144513bb1365134312b9125611f3118210eb10a2104b0fe70f9e0f470efe0e8d0e440dfb0d650d010c6a0bd30b620afe0a7509df0996093f091d08d30897082607f7079306df06c706b1069b064505fc0589052604c2045e044603d5038c033602e0026d01fc01c0013600d300490000) else (if page < 31 then (0x4c021c0840180027f83f41f40ea07303901ae0d5059028b5c1aa0b8050026410e018cc0438130009fe0de06c035c1920b7043815b00150080034010407003501680a4040008d404381500094006002d815808002080e006c0350107e83cc1b80d806b8354128054ad20cc0490132b48350124054fd07403941aa0c405682900c98c0af0548258110087c005602000e204d02080e006a02d0100016e816c0b4059821c06e035c0040013c09204101c00dc05e0200060023f41e40f10768398145fe0ee06b834019e0870277f83cc1b00d706a831812c056d7060028011008702000d4030015ddc57d051016808403a0110078039b00d7064831015a0a2049023411408802451026412408a044f402e01600af05682a414409204500a3541920a4051025012408c0450217fc1e40f10778390145d40da067032c11405b027ff83f41f60e6072028bfc1f60e6072036c145b40ce066032c11404f026ff03e01e00c103401800a00480207f03e01e00c103401800ac050024010377164c1440420115950510108045920a204902281139d8c9a042ce46490216763258300084040e4070834418a08402275036819c0cb045012ba819c0cc0658228095e40da06a034c124052f207503981c80a2a2049022810c084ea06d03381980cb0457303381900c7043011af80fc04001fc0fa07403580f005bae0d505c028013209604402175c1900a9044021c09c04801b4a015006801c00bc052007cc049022810c04c0034540fe07903b81a80c80420114d816c0a703f81d8070037017805a6c0b603f81d8070037017809802dd00e006b83541a00a20438180091580a803601a007803801680a404800c0045e40a004d01680a404000e0047b03b81d00e7063029bf81e20e806b835414408703f0123a01ae0d506803241100850246b83541820b805a8264110087c105b82c015e0aa053023805d520a704380d805d88c1b40ba03f81f40f6042,0x161715db155e150814d9147613ec13bd133f12dc12aa1278121511cc114210ec106210190fc30f600ef00e7d0df30db70d3a0cca0c810c2b0be20b990b430ad30a560a1709e509a90984095f092008d7088e084507fc07c00784073b06f20681061e05bb0564051b04b7044603d5036502db0277022e01be015b00f8009500590000) else (0x6002b80f206e030810407c03801800bc04c00eec06e03341920850264a0150098034010406e018003c001fe0fa07b035c17c09f03f7e835418209d04c8216e00ff07803bc100071034014009c030ff06b830413e099047540214050006dc06c031018009904281e40ea04001ac001fe0fa077035c16e09c04281fa500c005401a0080038017801fb817c0af056829811c02eff06d02fc16e09c042dc02b41520a60440214051fe0fd07d82bc138092047822a000ff07e83b81cc0e406b82f814407ed706a828013209604280635c1aa0a004f826410a018f004281c000d64c1500a20147802b8100071034014009e03e017809a5205002680c005a0200070022000fd07a03b01aa0cd05e01f3a416c0a8053828810c026fd07603541a00cd0428133fc1fa0f707883b41ae0a2d4042815000de20cd060826411c085fd06a82f014009d04c821618108013f606f03601ae09302b7f833018c0b0054826410e071037813008203fff06602c015208e04381bc09804101f80dee208402681240480140040017fc1fa0f807a03c01d80dc06002f010007cfd07a83a81cc0d50517f83681ae0c005682a414009c043810005d7007802000e2068028013c05ffe0d705f028013e087fe04382100fc004d8864b0217802a0100071034014009a03801a80b4052008e040a204902281080420110048014004f004001c40d005002780c005e0200060023e01b00c005a02a014009904a0220070018ff07882f81600af055023805d0007f83f41d80d505e028013c099046021c0f9a00b8058028814009904402181080189483980ec06e034019c08c037014f202d01500a5051021006a005ff07e83e81e20cd06082f01600a004381f0081fe0fd07d83c41d20c90517f83c41820b0057829810e02eec07482f01680b005682a014408c04200d4058029d8c62305d01080758941b40ba02157d054028813805a01d00a004401e00e7503381980cb045013c09bd80b0056829011602c8003fc1f40ee06b82f80fd80080028013408203801a80c005a0200070022f20a804201e40d004401a80a4028008002c001e20ec06803001600a803f01c0063aa0d005c02c0140099046022010e018,0x18fb1864181b17b71753170a168c164316141597152614c2146c142313cd136a12ec12961240121111df116210fe109a10440fee0f980f690f200eca0ea80e5f0dc80d3e0cda0c500c070b7d0b190ad00a940a6f09d8095808ce084407e1074906cc065b05f80561050b04a8040403c50393031302bd0274021d018600fb007d0000))))) else (if page < 37 then (if page < 34 then (if page < 33 then (0x3fc1fa0fb07883601aa0c9044021c0912806a02a00f206802a010406a005e605b02b81500a70510210053fe0f1064030410804801b80a404f900840240013fc1e00e1063026410e077038015a800c00400104078038004f403981600ae0548290110085014001e980cc03601700a004d0248016000ff07b03c81e20e406f02f814407eddc57d051013c09a04b02100e804401e00e6602100fa05c02801340880350168050010005ee05d82c015e0a604700bbf81c20df03f012408e0078003fc1dc0e106b82f80fc077ff07803bc19c08003881a00bc050027811806000ee106b830416e0990440063841aa0b804c8214031fa0c005e02a410a0710368134081fe0fd070835c18209904902280c0040ec07002a410a06002080f406b40060020008203e01c00d406002dfd07603801aa0cf04281800997007f83c01de08003881a00a0030c00420100009fe0fd07d03b01b40d5060827812408a03e7f83b81c00d7068021c0c004ef005702a414e08404001c40d0050027810406e02fff07e83841b40d506082c0132092046021c081c209904982200a80189403c015008403801a008203801ac001fe0e106b8340132060a80420124013fa0d706a834c1820bd04f02481150007f83841b80d706a8183f41d80e006a834010a06002650415a0a504281a00700300148023fc1c00df030017c09ffa0df06b83541880a004c82140a8018e106782c015e0ad04c822010bfe0fd07883b81a00ad0387e83c41da0e00300133700f806002e81680a803a00f007002400ad6067012408e0078003fc1f40ee07503981c80de06b82880fd0007e83841aa0d004c8183f41e20ed07002a00d006002080e006a0290040016a01080280026a02100a8004ce0660144093e00c004001c40d005002681040700350168082881300920450218030006ce04001c40d6068028013c09a046018003bfc1ae0a004f821c07f700a6033010007103581a00a004d02200c001964c1b40ba051027813804201164c2c982e814409e04e008bf810807e0027802100e0004fd07883b81d80e105801c3b01780ad0548214059d00b505802a41320850146a83101480990460217001000500268104070035016808001c008,0x193218b5184417e11771174216d2167b15fe159a151c148f13f813a2134c12e8124411ee11a5113510b810550fe40f810f100ee10e570df40d500cb90c700bff0ba80b790b090ab20a4f09de0995091808b5085f0816078c075006c5066e05ca059b056c053d04a6045003c6037d02e5027f022601f701c80172012900d3008a0000) else (0xafa0e005101c80d4066032018008403a0110072d8150085014006402f5008500c80275014e08502a00a004fe008003881a00a004d01800b404000e0047f83f41dc0d7069831c17c07efe07e83b01b40a904f02140fc02cb805802a414808801b809c00fbb0afa0a202100e804401ce806b833419208804281237781c80d40660326f4082035c005602000e204d02080e006a0300168090041ac0b604f025c10a007fd076036815a0a904f0214059a00c105c02d81600a504c822010a018003cb82000ff07003041780b005001b80c004001800a400fd00c105482901320880144a019c0b605602a009c03801a80a400f2806a02d81580a80428150070035014ca015c0ac05401a007003501800a400fd00d806b8324188048023ca01a80b605402140d005402080a75816c09e04b82140affe0fd06082ec1600a00205602a014a035012c001fe0e106e035c192060da05782ac13c09c0490228057fe0f1074038415e0708003f41f40f107003540c004101e80d77715f41740a204f027012408a02100e804401e00e4b01c00ac038818009a03c0180092000ff07e83b01b40d5056828013c099049022810e07c8003fc1fa0e106f83041700b005002781380920457383601a00c9054822010e048e506c03541a00c90548220091d00e506c03541a00c90440123c019808003881ac0a004f026811006000c98047821c09c0188003fc1f40e706f02f80fda80b404e02541080359602b00fa04d01a80c005a024d006682bc15a0a9050022010f0007e83e81d80dc03c81d406b4107802000e206c028013c06002fe805802a413209704a822010e028ff05802a413008703881bc09e03f00c7c03a01800b405802a414809804400e0051c0c0e406a0330193b019a0bc05802b415402c86042008e18108043b805802a414c08801a809400b44086042016808203d01a807b60144099047822010c08400c6c42e883200900428b02100ac01e00c005c0240068003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb075039c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a034c1a40cc065832802ae806a832411e0880438122f81600af05302380e206f027c001fe0fd07b03901bc0be05382880fd3407e830417a07401c00d4048014e906482a00f20699403301500870340130070035,0x1a9419fa19b11982193918af184c17dc1779172016ca168b166815d115881525149b13e9139313151297121911c31152110910b3107710200fbd0f740ef60e4f0dde0d2c0c870c240bc10b5e0ad40a980a4109f80994093108cd085c07ec076f06e506a60650062e060c05a9054604e304a40440024801f2018f011100a000640000)) else (if page < 35 then (0xc005401e4072035ff070033c152087030010407e037f107781fc0dfaa0d0064831815008803c81a4053b00c105b826411008700c70035c192088043818006c02ed005c02d01600a7050026411008704200d4031c00d106482b80e206002800f8060026010002000bd80c005802b41500a2049023010c08404001a007003501600800095a41440920430213b819c0be058029810e04e0175e02800f8070032418008804382000fe079034018008203801b0067681760ac04f027010e02c0024a410804d0248090028008002f783a81cc0df06702b80ff4e08701b00a404f2907801fc0f207102780c005370078033815c07f03c81c40a004101800a7f819c0c004001fc0ec07102f014009e04602080f8070030c0042020008804101f00e006a02d00a002000bfc0ce04001fc0ec05e028013c08c041017ff03b817c0a904381f80e206f0177f03841be0c005b02a410e07e03881bc08202ee106f82b80fc0560177e83c01c20ad038012408a005a003f81e00e6067030016c0b0053023810007f03881040700360180082f20ff07803001600af053023810007103401840a004101c00c005dfe0d705f02e016e0a604b00dba01700af054828812408a04380a3fc1ae0cf06482bc09d7f042011004802100a002000be00c004001fc0e2068028010407002f0106ee2be85fc19c0c005102000fe06e02f014009e04d0210104070035018008803c01c0075c01e00be05802bc14c08e04001c40d005002780c3c01c00d706803241800ae054825811008404001f80d006002801040700370106b832414c096047022010fe00cc04001c40d005c028013408802d8003841b00d006082a41320850300103c41b00d0064831011007903480a7fc1fa0e106a8340132060fd06d030015209e04281c40da04d0207e83e01c20de06c03401800a00400183fc1dc0cf06082c015e0a60174001fe0f1076034015e070a0030010007f02080ec0700350187f82c015e0a604701c40de04f02080fe000ff07d03b81bc0b703f7e83c41b40ce06482ec15a0a004f0214059fa0f106002640c00540205f81fc08003f81e40dc05e02080dfc41d00d806082a413208804281c4083d80d006703241780bb05802b414009e04280b29c0ce03f81c40c2050027811801d3605c02d81600a905202200ec03e01c00dc02c007d8064831818807903881a7f41c20da06082e014009c04281c4063fa0ec06d033815209e04281380590007f83f41e40f107303901a00b005101c2520c004001fc08203c01c00be800ff06002fc1000710308104071fe0bf02080fff41e20bc056829011802ca703380dc06d028013c09a04600700375c1aa0c105b8264110085,0x1e7c1e401dd01da11d311cdb1c781be11b3d1a651a2619c318ea1887182317cd1791172d16a215e4154d14c3145313bc13731310122a115110ee107e10350fd10f470e2b0d860c870c310bb40b360ac60a7009f30976091308bc084b07ce077706ed0697062605a9051204a103fc03a6032902b9022e01ca0159012a00d400560000) else (if page < 36 then (0x1b40ce05d8278138085027001b6819c0bb0510278138092045013800c004f607083601ae0cf06482580adbc0d7068033c1940c9047013b381980ac02880b3c01d20c903c81a6e016e0af0548290110028b260da05a028813c09c04902280695a029c12806702a011408603701a00bc05002780e00600290057f03b819e0c005b02c015e0a604f01fc06e02e9b02d80ec03e01c00dc052019003fe83c41c20cd06482140993605b025c0fe07902080dc052007ddc57d07f030016c0ae05102000fe076037010808203801b80bc04c022010f702f815e0aa05300bbf814408a04301f800d6f41b40ba05a02880840340117e83341780ad055023c059fc0e004081e40e3820b7054826411008703c81c40d3fc0f004001fc0ec07103401780a0037017f802a0100071034013c07003701780a40110007f83041780b80578282980fe07903b81a80cc06402100d8050027011001ba01820b705482641100870147f02fc08203ffe06302a0132088043810407e0288003fc1fa0fa07883241780b505682880f8070fe07883a41920c005c02dc16409603f81e40bc04f02080e006c02f0148080011e20d00578280118088043e602b013808d043c001fe0fd07883a41ae0c905f02880fc071a8034014009e03801b80c005e0290100030011fc0df06d0338132097043817bc018007903881a00c204f02080dc06002fddc62106d02e80b404201d7f82ec15e0ad053023805de00ce04001c40d005e027811805ffe0bb05c02dc16a0a904b021c06dfe0d605d82c014c08e03881bc0ac04fff07702ec15e0ad04700bb6016a0a004c8258110018ff07082dc13e099043ff030010007f03b017809e04101c00bc041844168034c460ba05b00e806de20e9064830014e08003f810407002f0148080011580a802080c7f81f00de06c035c18c0b6054829c12c08703b015b18150099044021c06c02e0146002a00f2068030810406e03001780a4011dc0be05d82bc15a08e0176ee31095f41800a202d0100039fc0f004001fc0ec07103401780a003701800bff81dc0c005b02bc15a0a604f02380fe0370175c01e00ef06782bc1000710340140061bc0d0067831815e08e03f81c40dfb00d0064831815208803c81c40d3fc0c004081e40e3fc0d605b01e40ef7007802000e206802680b77715f414405a0210104074022010fe83c41c20d80680334140060e006703300c0051,0x1b451ae21a5819f519921956191a18c41851178316ec167b162515b414bf1476142d13c71371133512c5123b11b1115a10b6105310240fb40f1c0e1d0dc70d8b0d000c690c060b7c0b230acd0a5d09ed0970091a08c4087b07f107cc078d06e906ba061605b3052904d3046d03d6033f02c1025101e101a501690112009f003c0000) else (0x7f03c01c20df06702d815c08003f81d80e206802f0140082030fe078033816c0ae04001fc0f207002f014008dfc0f004001fc0ec071034017809e04101b80c3f81e008003f81d80e206802f013c07c030f005a02b81500a6047821c10007f03881a00cc03801b00c005c027f006702d015c0a804201fc0e006802f014008c0380187f03c01be0d606002d81520a604382000f206802f01580a004101878838019e0be053018005de00a804001fc0e206802800e006002f014801eb015007d03601a008203801680a404800c0047f83c41c00a6047018008203f01bec028013208804381e40a804101c8063f81e00e006002d815a0a904f023810e08003401800a004101c00c0041e00c004001c40d004f02080e006e0300178083c81cc0e405782b41560a2ad014107e83c01c00b5054028411408003401800a004101c00dc060005fe07802000fe07603881b80d005e028010406e030ff078038019c0c005782a414408704001a00c005e026811808203f01c00dc06a030b8830016c08003b01d408203e01c00dc06a0169603f815807e03881340820350180017f81dc0c005b02a414c09e047021c0fc0410175fc1f00c005b02000f2076034010407c03801b80d402dfc0fd07803841be0d006702d813208003b01c40d006002a010406c030017ff03c01c20df04001fc0ec0710340140082030017f8038015007903481829c140067030010006e02f014009e04602080e006a02df005402000fe071034013c07003501800a400bfc0fb07703701b40c005e02d815e0a6050027812808e04381fc06e02e00e5b028813c09c04902281080360025b02a00ec06802080e006e02f0148058011e00a804001c40d004d01c00c005a029002eb02a414e08702b00bbf81dc0d606002d815e0a8053027811c08003f81a00ac04101f00e006e0350170022f00fe07c035816c08003c81d00d0038d506482d41480a10440217601a00c9054829c11008702400a7f41e60db06c0354188054fd07503a41b60d806a83441920a90510153f41d00e506a831015a0a9fd06a82b414009d04c8232520ff07803001600af0530238100071034018409e04101c00c3c018008003e81c40d005002681040700350180082c98358138056ed066029413808d043ff83f41e80dc06082f013c09c04902280f97007f83c01820b00490218108080034014009e030ff06b835014009f04c815005d7807c01fc0f2074034010406e035fe07803b01b40ce05d82c01500a404f027011808503c81c40d003801b80c0058029b882a00d003801b80c00520079483c00fe07903881a009e030fd07002c01540a404601800597105b01fc0f204101c00dc04c016fe07802000fe07903881a00bc04f02080dc0617107f02000fe0790370178082037a003000f206102080dc05f2805401a0070030011ff83f41ec0e106b82bc13809904902280fdfe0d7057828013e099fd05d82c015e0a80520230058028a003000fa07902080e005a020fd078838016a08503000b2980cc035817009e04d016db82bc14e0860340118070030014805801c007,0x230b224021a9211220881fb01eff1e271dd11d3a1ca31c331bb61ad11a3a19e418fc1858174c16b41636159f14ed13fb1357130e125c11c510d310630fd90f4f0f060dfa0d7c0d260cb60c600bd60b800b2a0a5e09ba0988093f08b5081007ad073c063005cc05680505049403fd038c033502eb0261021801a8014400ee00970000)))) else (if page < 40 then (if page < 38 then (0xfc07803901ba0cc06002d01600ad054821410007103401700a004d02201040700350187e03b01ba0c005a02c015a0a4046010406a02cfe06082fc16c03fd606a82a01320950490228108079034015809a04401a80c0053fc0ae04001fc0ec05e02780dc06002f014fe835418209d04c8232500a8049021810807903880dc06b28054024810c08403c81a006e03501800a66810007e83e81d80dc06082f40f203801a80900297807c01f40f207603881a006a029c0054026410a079030015008003900c5a02a00f203901bdf829c13607f033816c08003f81d80e406402f014009e04201f00e006e026011007002400a003cb81fe0d406082fc0e2054027809bf815c0a803f81e40bc05902780e006e02f014809801c008fe07e83c019c0c005401e40d004001c00dc009b00d706803381600ae050026412808c0440214031500860340118082037014805801c007fd07883a41c00d706482dc15e0ad05101f80c1800a803f81e40d004101c00dc052020003ca418007f03c81040700370180083e015007f03c81d00d004101b80d4052007ff07e83d81e20ee07303901bc0be0517803000fe07903881a009e04101c00dc060020ff074039c1ae0c6057829b0016c07f03c81040700370180098040016b883e01800b404001e40e806802080f007003701a80537715f42e20c005102000b4050026810808203a01c00dc0600220070023c015808003881a00a004d02080d405a024f807802000fe07903a01c40d004f01b80d4061fa0e005d82c015e0a40460180059e00ce03f81e40e2068030813c08c0300077802a0100071034014009e03801800bc052007ddc57d07803381800a204001c40d0050027811808404101c00d406002f011008001dc00d806b832411008503881800b20518003fc1f40f6078035c19c0be05782000fc071034013c08c0300077803801b00d7064830015008804281fc0f206002c8104070019ee05d82dc15e0ad04700bbc41ce0d806b8324110048fd07c03d01e00c005b02a010007f03c81c40a8050021010407003701a00a404402000b00228813c09c043021000c004ae04f027010e0840170012820f006702b80fe0790388140082030014d0018007f03c8104070037018008380150084034018008804101c00d402800c0040017801ae0c906002dc1500a7044021c10007f034018008203801800800115a01fa0f007483901c00d806b83401920c0054025811008403f01e40d006002781200820380100017c015008003881a009e03801800bc0520200040016800f0070035c1920c0044021c10007f03401800a004101c0083c019c0cc028ff03c019c0b6051021810807f03c81a00bc04101867033016805101a6d02b813c09c049021405c006f607883bc1cc0e405d82dc15e0a204b023c06d5a01e00d406702a010a07f03c81a00bc05402800e00613405a01dc0e803f01e00e006e03500a7e83381760b0057829011804e0167803380fe07903881a00bc04f02300c001dfc0f006d03381760b6054028813c09704902140fe07903401780820380187f03c01b40ce05d82d81500a204f024811408603f81e40e206802f013c0820380185680b8833815008a04301fc0e206802f014009e03801800a4015fa0e106f03601ae0d004c8183f81fa0e106c035c1a00cf0600280100060fe07802040f2041,0x25dc24c3242c23f02325229b225221e1215620b120401fc31f871e531de21d241c8d1be91b6c1ad51a4b19da195018d3183c17e6175c16aa15c2153814a1143113a713101201118410ab0fe00f8a0f340e0e0db80d620cd70c660bc20add099a08f6082a07fb0757071b06b80621056d04ef047f03f5030301f7012900c6003c0000) else (if page < 39 then (0x7e02140f8022009001bc019c0b602880daf209e03f813c06e02000f803800ffe0f107003401820a605001c00c004001880a7f01e00cc04302000fa07403881a00aa04f02680f004c016007001fe00fe07d03c81d00e206802080e006e0350104001f80f8078837c1a00b005781fc0fa07903a01c00d005e02e013408203701aff83841ae0d006082640c1ec0f407303901a40bb05782ac145f80f006e82000fa07403881a009a04101aff03f01f00f006702d816808003e01e40e8068020fe03c010007d03a01c40d005502680f0061680a803e81d00d003801a80b40520140047e03c419a0c005a029013808502000b3e81e20ec075832815e0ad0357e02a010007d03c81a00b804d01c00d405a0290047e02a010007d03c81b00d005c01c00d405a0290044a41f808003e81e40d805c01a80b7c41d80c005e029010a0400167e033010007d03a01700a004d02200d405bf80f003e81e40e206802e014006a02dfc07801f40f2071034017009a035016fe03c01ba0c005a02c015a0a404602000fa07403881a00b805002080d406002cfc07803741a80c005a02a411808503c81a00b805902a0140082030fc07883b41800ad04001f40f205c02080d4060020f107303801800b6054023810a08003c81a00c00410105c01e00e006c035c19208804282000fa068030016409a030fc07803801800b4058027011808504001a00c005002080e00580290107e03001680b0056829013808c03e81c40da0410167e030010007d03c81d00b804d02080e005a020fc06702140f800ffc07c033818007f03e81e40e806c034017009e04101e00e0060027003e002d015008003a01a008203801a80b4052014fc07603001680b0056829013808c03e8104059e20e907083701b00d706802b41480a004e023010a0600165001800ac04282000fe04101e00e006a030016001a500f607702ec16e0af05402580d003801b00c00520079483f01f00c003f81f40f2074034017008203c01c7e02b010007d03a017009a04101800b4049f00c004001fc0f2074034010407803801bfe033815c07c007fe033010007d03a01700a004d022010405b0007f83f81fa0fc07d83e81f00f707b03c01de0ee07603ac1d40e9072038c1c40e006e036c1b40d4066032c19407883b419c0cc05e02c015e0ad052023c11808a0278134059ec0da05f02dc14c09e04e025812408a01b00cf5019c08502a003f38150085014003ee00ff07d03d81e00de05f02000fc0710340140061500860340118070030014809802c00e003ff03c01b40ce05702a013c09c04282000f207103401780a004601c00c3f81e00ce05401e40e206802f01180600280077e03c010007d03a01c40d005c028010405b9c0cc042813001fc00ce042818001ff80ec06002d01600ad052027011804101a80b3f018008003e81d00d805c02080f8078038fc06603000fa07903a01c40b805002681100820350187e033018007d03c81d00d805c028013408804101a80c3f01a80b403c81d40b37c07e02000fa074038817008202daf03780fc06002f815809601efc07803741800b405802b415208c04282000fa07403881a00b805002080d4061fe0fb07303901760a29702b80e204f02080dc05e00e003dc41f00c004302000fa07903a01a008c04101b80d401c007,0x2573252a24ee247d23e6230e22772177212120b120271f831ef91e6f1df21d8f1ceb1c471bd61b731ae91a6c19ef18f01818177416c31604151f147b13e413a812c3122c119510d710320f800edb0e510dc70d8b0d010ad50a3e0a0209c60921089707b2071b069106550619058204f804470396034d02dc02780179013000bf0000) else (0xa003f81c20d706002dc1680ae054028013808704202000fa07903401040700350148052800fe06002d015c08003e81040700300105a02a00fa079034010407003501800a4028008002ca01c00b405402881080680300104071980c004001f40b805002681100820380168083c41a00ad050027411c088c005402000fa0790340104070035014808000bb00c0050026411008403c80e4053e209e04e0218108029004ff83c41cc0b6054028412408604200b80536007f83801be0d704001840b80500107f03dc1ae07903beb02d812e08502b001bc41ca0d8064822010a048bd04041fe0ef03f01ec0e406a02d00eb5410a07203501980c80540240114084022a804301a009e04601c00dc06002900b001e6c0b605901d80e404201f00e807003701a008802c0120050018009f80c105e82e81680ac04e01f7a41680ac05402941440298003fc1f40f6078837817c0affe07c033016c0b4054021410007903a01a0098038fc07803741980b604001f40e806802080d806bf80f006e83301820b9054026410007d03c81a0082028dd06c035c1aa0cd06202e813c09404902280a9ba0da06a833417409e049022a500b4054029410a06801c00d0060008a8052821406a025fc07883b41800ad04001f40f207402e013408804101a8083f81f80f8078033016c0ac05402000fa07903401700a003801a80a4011fc0f8078033016c0b405682a014a08504001f40f206801c00d40600290047802b8062029fe07c03c015a0a504282000fa079034013407003701a80c0052008fe06082e416c0ae054026410a08003e81e40d0046014005801179043013c08c02600b002000ff80f006603041720a804c81f40f206802e00b4051fc0f8078033816c0b405602a00fa07903400b3f01f00e406c03541a40c405f02f01760b405502500fa07902c81534019c0c905d82c015a0ab050027810bc20d7068030013208103e81e40c0040e106e03601ae0d5068031014009704a01800a9e00cc04282000d005c028011005a006fc07c03c01c20d806b03541a00c005a02800f20680300158083f80f0066030010007d03a01a00b8050022010407002dfc07c03841b00d706a83401800b605a02b014007903401800820380165402180d004601c00a404c02400b003800f50086034011807003701800a402c00e003d0419c0c005b02a011a08604001a008c04101e00e00600290100058010007a083381980a804280c005a0280100022f00f805c82000fe07d03d81e40d003f01ae002d00fa07902080e006a0300120080029680a803e81d00d004101c00d405202400a0023841b80d806b83541a00c7062028012806002a7f035816c0a804b81e40d005602080e0060029003e232c983681580a204e021408402c011001b6815809e04e0214058006fc07803741980c005a02b00fa07903401700820380180083601aa0d206202500fa07903a8167f01e00dd06602d015807d03c81a008202cff078835c19e0c9047013afa0fc07c030017208604001f40f207403601a00b804602080f007003701a805801c008003ca01c00a504281a00c003801800b0052008ae05401b80d003e01c00c005e029003ec02d41520a004c822010a018,0x2458233e22b3220f219120fa20a4200d1f9d1f471ebd1e3f1e031dba1d641ce61c5c1bd21af91a961a4019dc193818a117f0175916f61678163c157e149913a7137812a011d5117110cd10360f5e0ee10e640dcd0d500c850bd40aef0a6509db08e8086a07df075506be0627058304f604a003e2037202e80292016b00e000630000))) else (if page < 41 then (0x7d83c41d40da066032c11407b038c001fe0f606c035c1aa0c105e02c014009c049023c11408502b011c0819209903c8167fc1f80f006082e01600ad050024810c08404001d00d806802e014009e040e006a83241500a204201e40d206002b0122000ff070837c1b40c105682801380920450102000f106d03401980c105d82bc14009c044021c108040a2049822809e04d02580e803c01cbc821809e04601b80a402c008003eb83541820b504c822010f0006082f81760ad0500103841ac0d506082b41320870420158009c20de06c035c1aa0d0063028012c095030015a000e106f83681b00d606803301820b605802a013809904b824810e08403c81a00c005602000a6000da06082bc14009c04902280fa04001ec001fe0e106f83681b00d006082c015a0a004e024811a08a0300103841aa0c105682741334e07883bc19c0a802f014008c0280075a02a00fa07403400e006a02d014805000bac0b405602a00fa07403401580700140047f03e01e00d606602d816807d03c81a00ac041fc05f02c014c08e03e01c40de04f0177c03c01980a804382100fa07903b01a008203801ae082a013207d03c81a008203801a80a40320140040017f01f00b904001f40f207603601a00b804101aca41f008003c81d00d005701c7e03841b40d0056829813c08e044021c0f804101f80de800c004001f408203b01c00dff816c0ae02080fff819c0b605a02b810007602f014008c034f806002000fe07d03c81a008203801b80d7c01c00cc06002d00fa079030014009e04402080e0060020002fc030010007d03c81d80d004101c00d4060020f507503981c80d505a828b741a80b404a82100a9c00d806a82a01440a004c825811008403e81e40d006002080e0052018fc07803841ba0d606a82a010e08404001f40d005602800e00600290044a01500a704201a007003701800a4011c20d7068033c1940c6047013bf01e00e106e835410c08403e81e40d004101afe03c01c20dd06a82a010007d03a01a00820350146ee2be84a419c0a202f013c09a04602101040740300110038018008b404201f40f204d022010406a02900a0017c41c20d806b03541a00ce05002740c0056fe070837c1b40d606702780ff6808403e81e408804101a80a402800c002e6030016808403e81e409804402080e0052014f1077837c1800af04001fc0ec05e02080f8078038d805b82d414009904a022010ffc0ee06002d81600af053027811c04101b80bbfc1e20ee05d82bc14c08e0175b016807403601100780380120030013581a807902c8127741a80b404a821006b680a803a01a007803801a80c0052014002df01f808003f81f40e805b02680f3581380870420158009980a803601a00b805002680e00600290100038010005bc05301f00cc04001f40f207603401700a004d02200f407000c8003c41dc0d005801f40da04dfc07883601ae0a004081e40c00419403f81680a804201f80f206801800a6980cc03e816c0a004f0268110019920c6057825810e027,0x225321e320fd20ce1fdc1f521eba1e081d981d271cd11c7a1bfd1b661a3219a718ce18851807177d16f3165c15df153b148a13f3138f12de127a123e11b4112a105f0fc80f720f290e440d5f0ce10c7e0be70b430a6809de095408f1086707d0072c06c9063205cf0552051604cd044303d2038902d8020c01a8013800ba00490000) else (if page < 42 then (0x12905a01f40f204101a80a4048014f607083601ae0d5068028013e09604a81800adfc0fd07083601ae0d406803001600a404e026411808504001800a802cd806b83501800a8050026411008003f81f40f206802a010407003700c001ed815007f03c81a008203801b80a402c007f105f02d81600aa054028811c08604200dc05c029e006002640f20599403fc1e20e005402380d006002080e0010007ff07703681ae0b005782a414009c04c824811c08a04380ba980cc036016c0a004d02200b4019e00e006a83401800b4054827011808504001f40da06803001400700350105001c00c005a82c010a08003e81c40da06001e80e0041fe0f1070035c10e0600276002d00fa0790228104070035018008000b4907c030017208604001f40f2068023010406e03500b0038010007ff07e83c41b40d5056828013c09204502140f94907c02e410c08003e81e40d004601f80dc06a016007002000fbb8afa0fc06002d814408003e81e40a004d021010407003701a80c005a0220100058010007ff07883801a008e030012408e007e006702d8150085034018009204100b001f0015008003f81a008203801780a4040007a403200d0050024811004e008003e002640f20590247d03c81dc0ec07303901940aa05166032018a0a5042013400b7105a01d007803801a8090029f20f107083541680a904e0264110087038018006a018ff07e83841b80d704c8183f01980c005a02000fa07903a01c40b804d02080d4060014002dc41fe0e106e035c1800b404c82000f2074034018008203c01c00dc06a014ff07c83841b80d704c8183841bc0d806a8334140060a703380fe077028013c08c03f0074d016807d03c810406a02901200526410207902c8120083900b605701d80e204f024010407002600b6002d810007d03b010407c03801b80d404c016ff07e83c01c20d705f02bc138099049022810007e03c81d00e206802800e0061e00c805702000d00500278120082037003ff83f41c20de06c03540c1fc0ce06001fc0f2076038817809e04602080e006e030f006002000fa071034013408203e01b80d7841900b004c823009c0480177f03f41c20d806b833c1800a00400183601ae0a004c825011005900bcc81e40c2059b405601d00d804d02080e006a03001680900290007e83d01d80d506082f015e0a004e024811407c02078833415a0a00470223e015008003f81f40f206801c00dc06a0300148090011fe0d7060827c1320879483fc1f00f107603601ae0d506082d014009c04b024811408003e81e40ac04001c00d405202400a5041800b403e81e40a004101a80c00400140070016f00ff07c03dc1ae08003c81d00d0038ff07e83c41d80d505e027813809204501f2fc0fe07882dc1600af055029811c08003f81d80bc02ec005402000fa06802080e005a02901000170016c08003f81e40ec050026810406e035016808002c0079602a414a0850388134078030016fe03b01800b405682a413808c04281f406a02cff07e83e81e20d705f02bc0fd0107e836c1b00d706a82f4128054ff07803601ae0d106403041720a804f026410c08003c81a00a804802000dc06b7807f83f41f00f106c035c1aa0c1051028013c09c04a024811408504001e40d005402000e006e035,0x252d24bc24252340224e21c4212020e4204c1f8e1f1d1e2b1d791d231c991bc01b291a5d193418c4183a17b0173f17031693163d15d9152814d21407131412be126811f71186113d10b3101c0f1d0e930e3d0d8c0d020c9f0c220bbf0b900af90a4709fe094d090407c3071e06a00616056404da041c03ab031402b1024001410000) else (0x1fe0f007083601ae0d406803001720b405682a014809c04c825812408c045021410007d03c81d00e206803001580a805002080f007003501600a400fc20d706a030015009904b8218100079034015009204101e00e0061ae0c0054026412808604001e40b204101c6b83541800a804c821810007902c8104071e00e106f835c16c0a204302100f206802080c3e01e00e106c035c1aa0d0066830014009704a02000fa06002a7f033816c0a804301e40d004902080e006e030014805800ff80ce05b02a010a07c0340124082016bc05302800f8066030010007f03e81e40e2068028013408804101c00dc0616c09e04e024810a0360037e83841b80d806b83541a00a004b82500fa06002a78033815008604281c00d004901c00dc06002900b5402180d004f02480e006e030014805800ff80ce03e012408e0078003d01c20dc06c035c1aa09704a01800a9e00e106e83541980b405802a013c092046021410007d03c81d00e2068028013408203801800b80119c0cc05b02a012408604281a009804901c00a402d7106401a00a0049023011001171066030010c07d03601700b2050026812408203801b80c005e016003f8830015009904001e40b2038ff07883bc1ac0ce05b02a00d005e02b0124083fe0f107083601ac0d005b028012e085030001fb01b80d006682300980490228017681680ac054027813808703e81e40d004101c00d40520140047083601ae0d506802e416e0a004f825812a087030015afe0ae03700f806002f015003bf81680a804381f80fa0790340104052014,0x11ed10110f390eaf0e250d8e0cc30c050b880a950a3f099b08f7086d08240799065905b50551046b0408037102da026a019f00ee008a0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2715 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (8111+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8111 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8111 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8111 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8111 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8111 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8111 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8111 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8111 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8111 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8111 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8111 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8111 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8111 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8111 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8111 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8111 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8111 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8111 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8111 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8111 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8111 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8111 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8111 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8111 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8111 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8111 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8111 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8111 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8111 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8111 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8111 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8111 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8111 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8111 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 8111 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 8111 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 8111 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 8111 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 8111 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 8111 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 8111 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val) < 8111 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 27, refAt (2688+i.val) < 8111 ∧ rawSeed (2688+i.val) = rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2715) : refAt (i) < 8111 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
  · by_cases hp21_32 : i < 2048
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
      · by_cases hp26_29 : i < 1856
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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
    · by_cases hp32_37 : i < 2368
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
      · by_cases hp37_40 : i < 2560
        · by_cases hp37_38 : i < 2432
          · have h := seedPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
        · by_cases hp40_41 : i < 2624
          · have h := seedPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases hp41_42 : i < 2688
            · have h := seedPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := seedPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8111, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2715) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8111, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2715
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x103f042f806840eba072103fe81bbc1b7a100b04238410c10a2003708b283cfc10360bc704f8834dc2982128302fb813a4104e03f3047c81c6c0256114f008e849d40f2e0e8d099f812841551071b809a804341256100b03778252410be0931074a82f4c1d1a089505af81eba0dfb04fd081f81d7c0e4607ff037982e2c108a084903e483a5c10a20f3f05e382f0c006e0e99011984594147606c5840e820a40b8704e30a60413f6207e04e506d6853040ebe072303ff81bcc1716081d03e483a5c10a20f3f05e382f0c006e1165074c4029e05fa0307018b824ac207e0949042f824cc12620e1904df81d2c0dfa06c503bd840840ece077d05e4824141b5a077f0053825dc12fe098904f8827ac0ee20773008c821fc04260ccb05ec808f405c20237011f8011c00821127074a81d8c239602f7051b834ac020a0c2905d482244119a0ef5077d84674092b025b06b44029e137e077d06d681dfc0992077b048281bf412660fd905e381d9c12561021036281db40e9602fd0183840fc1292085f04988386418fa1285081284a0c1f1e04e90273817dc0ee600d10065826ac07e60213066580b84050e0243011b808fc223a00a703b88046410fe0fbd074a804c4216a0045004f8472c233a0e8d0090809d41662025506148340a014f076303b981df40ece092b0810840fc1292096302a28029c08fa047700a08046402f20e95044684672014f0545024a811440b960f9d04f28394200ab02ff0a798534c0352094906f080bf4060e09bf00d580c5c065611ad0495840fc10be093304988543c1c3201a100cd804cc294a0e6d0a3d81c6c172e090500538540409fa08af038181b340b86097704f8827ac0f7a07bf051c8084c05c20233011f801b40b8e0367074e804c40232011b008b8344c178e106f03a781c0c0d9a0d1305e382134175e0b7705cf81efc042607b90264826fc163605bf062d847c4133e0e3b07808108c0852079d016780154111a0255080b828f20b8f03f303da8398c09d2111c82e1c1b340e060905018b824ac207e0949042f824cc12620e1904df831f4250a10250941813a409ce05c702e181efc23e2021306aa82f1c05c20233011f82f0c223a006b0036800fc10ca003108b083a540f060ed7017b422be2a020e19049582e5c062e0949042f826fc049a00cf0a09822bc12ee098904f8827ac1ef20a39011e808cc15ce006d00768473401e21161017b81194195213ff03cf422be1c32024d006782b14007613670a80824ac172e09330498826fc18fa1285081284a0c09ce05f702e38170c1356150701f98394406f612ab09ff413f629a60133017f853cc0352094906f080c1c035609bf018b846b4294a0e6d0a8780cac05fa071b00cd8029c2a020e190495840fc172e0905042f824cc1262147b045781c0c0d9a0af504bb827c413d607bd03df828e40426023d015a80b8404820233011f801b411aa03dd01b38182c1d3a0131008c8344c178e04fd058d841be09ce04df08f8413f612ee02fd018b824cc126209bf02618122c09fa11f1025c80f0c1c7508d580d580fcc0f6a08d502d3844741c860db1827482c6a15eb06cd0381824141256085f0499824c41c32019b0099806ac1cda0c7d047781334098e07bd051c807d4047a02b50120823542a0a11f105e3841bc178508d583de807d40d9a07b9038181d3c07e607b50136851241b6202a904668234415e908af870c824ac172e085f04df80934019e1413056282354235608ef04f883de4147201f50916808f4056a0239046682344224e0ae70a0880a9c014600ed015f822bc28a603dd0a0c446ae098e136d07bc4029e1c32092b081f80c1c05fa071b05cb82414062e09330498826fc09ca14c1005381c0c0d9a07bd051c808fc0b3e03f308d58165c14a204b508f883a54178e10d3808c82f0a0b3f04e502cf8169c0972048b061c4029e137e04e50a60836b41c32092b05cb80c5c1266093101268033c28260f79051c84db4047a0233011c830e415ce006d00518169c202a1107005380fcc22c20597052884ca21f9704e504df841040a1205a7024580fcc0b2e04b885cbc402c27f607c6838dc24ac207e09490499824c41c3209bf037e81b140ef6102103b382f24120a00cf038d81dfc172e0f8f04f881dc414720119011e808fc1d2a11cb057343e3e0efe077b04a483864137e12850941813a40ee60ccb011e8040c15ce089108e58119c26390b9783b3809340ef6074b070c850bc11de09f103b8828e4245a14c7011e8233411a201b5089383e3a11df0e0b02d3814120e3707670067809340ef6074b070c813941b5a14c103b8828e403ea122d0a63808f4056a02a7046682344036a0ae7047883e3a05ff150f070c853cc137e14d300cd804cc035601a90a52839b405fe06e9038d8505c10720777056183d4c120a030101978292427ce139503ec8439418e609b7011985304166e14b1067140bfe2a1e0e190a79826fc29a601a100cd804cc035601a90a52839b428f6152f055281b940e2e0757037181c540fee0b9707b581dd410620fcb05e482e141a8a0905079c854c405f602ff049d80c0c126a07c10477820cc1a9e128504bb8262413e209eb040a82084264e0fad009184afc0f2207a906fb83844106a129306aa8074c047a02430119808fc224e0cc90869804c4174a014b05bf82fdc109e08d105d882ea4175a0423071d43846137e120b0618853221a9f071707b58139409d204e30949820d211df07c10418824140dca06e3038b83dac1a8a0aa507e58252c0eea07f7038a81d5c1c3209bf06a78033c26ce0ac5001c854cc06560e1104bb8262413e209eb040a82084264e0a3909168048c257e023d01438090c04660239046682344202e07a90573801b421a60d7500518109c00be03dd0844823bc191211ef00bd824a426a7090b057743846129609bf019581e441a9e07c107e5820c40eea0e190a9a820d424de14f903d481f5c138203dd0a7d838441c8613528a9ac1e440f8200cf06a783f2c10620775038b81b942a69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd11046ac03c4070600908457c24c4126609ab042f847f20edb09050495840fc280a0fb10415804d40466003707da82cdc0456116508a88306c04360ea1040f80d741afa106703a5c04c412fa1508838dc53cc294a0e6d0a69806ac026609bf0a878386405fe09310499824ac129201a9018b846b41bc20307002a851ec065600a7037e8132409fa) (ReplayFast.packedGroup 1 0xaf5872d82bd402560cdb094684ab4111e0b59820d8270416b10af581b38084c120a092b081f8217c1d2a0131017b804841afa09750447825bc24ee))))
def a0 : List (Nat × Nat) := [(42,0x35c1aa0c0054026410007d03c8164082038), (83,0x3c01c20d806b83541900c005c82d01500a204c825410e08003e01e40d00600248104070028), (383,0xc0054026410c08003c8164082038), (586,0x17e07f02000fe079037016c07c037), (638,0x7f83841b00d706a82d01500a2050024811408403e01e40d006002480c0052014), (719,0xff07c83841b00d706a82e413209604a81e40c0056), (737,0x7083601ae0d50678334140060), (739,0xbf03f81fa0e106c035c1aa0c005c82d81680a804001fc0f206e0300104070034), (866,0x1f80e106c035c1aa0a003e018009c04c), (894,0x1f80f007083601ae0d505a02a01440a0049022810808003e01e40d006002480c0052014), (909,0x6b83541800a804c82000f207002c8104070035), (933,0x2900ec06e034019a0c805881a00a004c0248118010005), (950,0x7f03f41e00e106f83701ae0d006703201760b705a02a011008704001f80f2071034015809204101a80c0052014), (1111,0x6d033814409e04e021c09c004), (1130,0x4b81760ae05682ac0fe06e02080c005e00e), (1143,0x7e03c01c20dc06c03401800b905002000f2060), (1402,0xa7052025c0fd07803681ae0ce06402ec16e0b405682a014c0a204f027012c095049022811008704202000fe07903881a00bc059028013c09204101c00d806a03001600a404e004), (1452,0x2ec16e0af056829811c02e), (1703,0xf0070837c1ae0d405402140f206802a0140070030), (1752,0x4001c20dc06c035c0c005f), (1800,0x1fe0fd070835c1740af04c8248114060), (2021,0xff07083601ae0d506803001720b4054026412c09503c81800ac038), (2103,0xb260e106f835c1680a204e0248114034), (2153,0x15a0114084026812408a00a), (2473,0x7203501980c805f025810807402200f007002400a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a90a52839b42a1e0055036a81c2c1cfe07e903f381dac0fda0f5304828239c04ce0a93082780c5c1bc20f7b08d680c1c0f6e0037074c808cc22ca022b03f1827c429820fcb027181fc405ff021303f24099e0ed607ed0473826fc10ba0301073d829240f9a0c7301198041c0fde0dad0a5484b82020f07ed0114832e4147201f903c381f8c12ba00a784f882c3200ab150f0a79826fc29a601a100cd804cc035601a90a52839b428f60e19017f824ac1292103f002a8505c1072077704828029c0f8603050a0f846b4065207d90612825141286093f018980f84020e04c902c28125c04ce097f04c4827c402d608170a078533c02361243079981e4c0a860ee28133c1f0c060a04c902c28125c0936094904df8507c0fb2077703fc81d641072092b0499824c41c32112d0898827f4107a118907338334401da12b10a1381eac24f20a7b044a82344042e0cf508c9832b412fa079300b58503c19aa1243001880fdc102e0d330924811d40b95016b82048327a020f09330373824c40e320bc9041c824140eee07f903ac824ac207e0e19041d850dc1c16097f04f8827ac102e0ce30411828e4047a02870120808cc047e14490035801b400b60107008c821fc007a015300ab804c4216a01b500b584b2410a2109f012b8091c04e90107840b81b9c0e3207f903ac824ac10be140f045d8327c01b603af0201838c402060793008d82254119a14ed05794029e29a6019b0a87801541072090503bb8505c05fe092b081f8252429e609bf00d0804cc035601a90a528041c060a141f08d680ca40fb20c2504a1824fc062603e101da80edc076200a702648125c04ce097f04c4827c4193e08170a0783eb40232079301c48150c1e65026783ec81ddc137e112d0898820f423120e670668803b40f56125501658085c247d00a783bb824ac10be0e19041d850dc1c16024d04f88029a020f14d300cd8543c00aa0839048281ddc0dce07190a0b80bfc1256103f04a48217c12660931070c853cc137e013300d5806a4294a0107018380bf42456140f05e3800dc1d32010d0052808cc22ca14bd059b808ac102e083b060d827c41a6e14c10898817dc107a0a3b05b78085c10460a7f03d58335409d6026701f983a3406ba047f083380d9e12fa0ef28133c1eac107a09330373824c40e320bc904a4826fc1d3e0c4f04a181f64232600ed082a81e4a020f14d300cd8543c00aa0839048281ddc282e02ff0495840fc1292085f0499824c429e609bf00d0804cc035601a90a52839b4065e0a49019483e9c184a031303ec8099c04da05a702d1849141d6a07ab040b83eb40f2609c10053813241cc61025024d8125c12fe09fd06ce848c41bf900a7840b81ddc0dce071903fc81d6410720e19041d8338c019e14ad051c848b401d600e5015a808cc11a202a105298312200ab14d3017f824ac207e09490a878386429e609bf00d0804cc035601a90a5280c5c1bc211ad002a8407c0eea083103e08505420fa0037000480294046611650a5e82054106609f10a6484a0c198e0834802ac0bfc129214f304df8534c035601a9018b80cac235a0de10495840fc10be093304988543c1c3201a100cd804cc294a0e6d0a3d80c1c05fa00550053813f40dfa0107038181b340f8e07cb048280f74178e0bc301b3825dc13e209eb03de81efc0232021306aa80b840466023f02e3801b41d2a0d0881b3c24c4125606cd05e181f1c120a07cb018b840fc1292085f049983864137e0c7d094284094250604e702fb81efc135603f301098355404660237011f801ac00da003f0432800c406ce0e9503c183a3405ee0e5b03ce825d4111e096f046a80e3a07bb07c7048281f2c062e092b081f8252410be0933049883864137e069704bb827c413d607bd03df8084c1aaa023d017080a1c0466023f02e3801b407ba0367074e804c40236106f03dc81d3c149a11f104cf838ec1f22042905d080414109e08d106ae41a5e1266093104df831f4250a04e708f84041e294a0e6d0a69806ac026614f304df8543c1c3202ff0498824cc1256094900d480c5c235a0de101838015428f6032b0053813f4207e071b048281d2c13e209eb0083800dc1d32023308b281846045603c5840f80f06042608128083c53cc0e9609eb04f88262412fe0977038d852941cda14d300d5804cc137e150f070c80bfc126209330495825240352031708d683784060e00550a3d80cac014e06fd027e81a840d3602fd03108068403360fb10083813a409ce04df057a822bc248e0213090983552020f0f790482813240cee02fd018b824ac207e0949042f824cc12620e1904df819f41cc603f3008381b7c0fea071303aa82e541a260bc705c283ce40782023d0143808cc047e1127003680d9c1d3a0131008d82934115e099f071d82e9408520b7f01e1c34ac1abd03c183fa82e54170a0f3903aa82dbc0456115d010b80d7422d6106702118403a020f03f3034a819ec1256103f048283de41f5a063503348199c21d20ea501838186405fa0643018b8187c1292085f0498838640d1606a30324818bc0cde0671033f819cc0caa06610109835540d0a023d0143808cc046e023f0035801b4007603670313818ac1d3a065b00988046c0cb20a4d07a281db40cc60e3b01e28108c085203c301e0819140c76064f00828041c0d2604b9031f82244013e0487094681a3404ea066b015e81a5c0c210a4d82418316c09720587052641db6125609330498826ac22ce0df7072d83444255a03830446803c40121074b8a6981c6c120a14f30a52839b40356013304df8543c1c3202ff0498824cc1256094900d480c5c235a0de101838015428f6032b005381bf4099204fd017e840fc03360c7d094284094250604e90273817dc135603f303b682bd4006e0e9908b2804d404660a3b05b782bf40456115d04098306c042e035d06be8106c0e96116a857ac24c4126609ab048280c5c1256103f04a4804cc294a0e6d0a3d822bc04260d5501708090c04660237011f8447400da0b4701b382bd422cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b7006180ed40ee903b7836a81c2c0ed612eb07a984fc2076b00c3006283ba41496076681d8c0d740fce082d017880bac106203af8769820d206bb09bf013381fa406ba07ed01768462c1b5a07ee81aec26fc13f20a9709d881fba04cf02f101778099c2502084506d6820e204cf02ef054b8501c107500558a79826fc29a601a100cd804cc0356) (ReplayFast.packedGroup 1 0xf7605760ebf010080a9a076b04c7022984eba00ab14a50a69806ac033601a10a7980ec4137e01a907368015422fe))))
def a1 : List (Nat × Nat) := [(42,0xc005402640f2059), (83,0x3b01c20d5066823010a04c), (131,0xb803c01c20d5060021410007d0340140080030), (181,0x3f41c20d505a828013a08c), (307,0xe106c035414008103c81800ac041), (383,0x19c0c003f81c40de040), (430,0xe106c035418009904081e40c0056), (435,0x3b01aa0d0066832816204c), (471,0x7883841ae0d404c81f80c0054), (472,0xe106c030013208103c81800ac054), (474,0x7083601ae0d5068033414009704a02140c0054), (475,0x6c03001500a205002640f206002a0100072018), (480,0x19c0cc03f81c40de04c), (481,0x2fd164c2800a204e020008203e01c00d4060022), (482,0x1fc0ce06601c40de04c), (494,0x2f80fc04001fc0fa07703a01c80de04f0268108078022009002800c004), (776,0x5c01fc0f006703301000710340140098030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x317076683b3c28f605430a218491c10e60185008c81c6c0bee04e902718224c11b607d503cf8102408ce0f6680c2c534c026614a500d58066c034214f301d880154137e01a904a7841141cda09f904e882a2402860f2907bd80fa41d9e0ecd076980c5c1bc20307017e8150c28860a9700c281f4c11b608e1038581e7a0a870e6d04fc8274415120f2900cd804cc035607e107d8804dc10e6054302758046411b60e9507b381eca0a8701ab054b827e402660543040f8236c11c207b30385c42ac274d0697806780c5c137e09650273838ec0a1211cd024582b9c0972027f0385417de13f209d10544813ac288606970794831f4152e071b02748138c09ce124704d5822fc0faa1443036881d440e0e00cf01268217c0bee0467009083d9c0f3e144701108223415ce1497008880abc119a08d100478504418120ec0838dc142428ce048b074a812e40502070b89f4832420d2f089b0439850fc248e13e90a7e40f76288609f904e882a241e5214c102738491c023203dc8275c27e413a20a890794831f40fc20fb103b081c94100206f705c6804dc10e60119043f82f241d2e0e950275821441ece146703d98511c09c604e70734820ac1356016306d5822fc07e7140308c240616019e024d002a853cc137e14d300d480684129e10450a52839b413f209d105448050c1e520f7b01f48378405fa0307018b83b4c1d9a0ecf00d58066c076201330a3d8150c288607d30a60813a409c604e703ea8491c07ba012b043285394014208910089809ec030a03f281eec21cc288614c1027181f5409d200cf012682744152e09f902fb8119c1ece144701ee82b9a0bef00cf0204804c40b8f089102d1c04ec02050543806780934026601ab03f083ec4103e14c102748138c09ce082b009b813ac025608650a72802841122011300c282b9c02ee144700748156412ce0351092b413ae10e600cf012682744152e09f9074a83d9c288e0e6901eec4564022613a7005080cec12c60353829e84c52026f00cf0126804ec05020137057384a44192101438a79852941da614d300d4801541d9a09d100d5826fc152e09f904a78066c034203b10099851ec20ba030107ef80fa4294e03b501a9820740ebe072303ef8212426fe08ff0437804e4028608db047081ec40f32095d06c08262c0262096d0a8d4050e29a601330a52806ac033601a10a7980ec40352005507668417407d2094f04df80c04294e0a9701a981f7c1da60849009c8096c01da125505c583a5c10a2072303af84dfc10de10450379827e413a20a8905e483f7c076a081d047f81ffc1fba092b063e83b3c1cda147b01ee820a409c6050902668132c135608bf00a183604025613a700658523415ce089108c282f6c1ad200690031845ec23da07b080a1c21bc01da025b047f804c40252086b06bd84b3402c2089508c2805641ad2014308bd82caa07bb09bf054b81f7c1da60849009c8096c01da125505c583a5c10a2072303af84dfc10de06f304fc8253c13a20a8905e480c04076a081d047f824ac18fa08890091835cc0262006900318360408b207b109d384ebc01960f87026582b9c119a08d100c383aac1ad2013d08bd847b41991013980768096c02760281009c837ba06a714a50a69806ac034214f304df827e4060201a907ef80ed400aa094f0a538417407d20fdd0495831f41d9a09d1054482a5c1d9e104500cd80ec402660e6d0a3d80934019e0353044b82274113e089304518236c11c20da109d38257406720d8106738262c08ae03dd0a2181c1c0ea206d103e781e7c12da07d501f081424190a04e902c681024122a012100918548c1782099905e3821341e7e0baf042882ddc08520b7d0707806d417320b8905c283ce408ff0bb705dc80fde16fe08b7069340f86049a04cd09e384bf207bb092b0769827e4129e09bf04e882a240fc211e103d980f8412da082a81a9c529429a601ab00d0853cc137e09f90180806a41fbe03b5002a8417407d20ed307668066c0762013301a98228411fe143f06cd8207a06a700cf01268529429a601ab00d0853cc137e09f90180806a41fbe03b5002a8417407d20fdd0495831f41da60ecd04a78274415120a97076784114033603b10099839b428f603dd01fb8510c0e0e075103e981b440f9e035304cc8256c0996098b028484ebc190a088f02748138c08ae045903ea81634122a040900908048c17820bc7042683cfc175e085105bb82df40852130f00da82e6417120b85079c82ee4224e028f023ac0abc054d042980f780804213d040980678102206a714d30099852940356019b00d0853cc0762005500d48417407d203f70a21826fc129e104504fc82a5c13a20a89076683b4c1fba030107ef80ed407ba00cf0a3d8548c06a60e43028484ebc09d204e3022c81f54024608890204c04c40276028100c480fce15ce0dcb064840d4e29a601a900d0853cc00aa094f082283b34137e0fdd0099852940356019b01d88417407d203f70a218548c13f2030107ef80ed40fa60a9704e882a241da603dd006780934294e092b076780fcc268a020309ac82b6c262604090448804ac01ee00f10a2382f7406a60dcc8204c1f540246088909a082f7207e7024d04e8826fc152e09f904a780fcc274d03f78a528534c29e609bf00d58066c034203b100d480154129e104504fc82a5c13a20a89076683b4c1fba105d01f480c041fbe03b501ee8529c12560ecf0099839b428f607e108f081d840e4a0801037b82e34103e0bc9074b8214407c2082b027181424099a00ab026580fda015700cf0126804cc29ba020309ac82b6c1122144f0989804ac015503f7840f8093413a2094f03cd80fce12ba033906c084c540a82130e81f0c033c049a03e90180824ac137e0a9704fc8253c024608890a71804c41b02045909d384ebc040604cd09c380a82015700ab05ee40f76019e024d049582174026601ab07368226c10de10730a1f83c6c23c2018701578096c04aa070703a88548c0da207cf02658142409d204e303ea80f741d85) (ReplayFast.packedGroup 2 0x11a882fbc015429e609bf0a69806a40342094f0822852941cda09f904e882a2402860f2907bd80fa41da60ecd00d58066c0762013302fb823fc11f2070b0a2181f4c0b8607d48385c207c0b86082a82fbc529429a601ab00998066c29e601a101d8827e41da601a9002a8253c208a0e6d04df82744151201430794837841ef603e9034b80bf4060e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14c102748138c09ce082904d581c2c0256115703d88259c06a21067054c85084019613a68385c212401da09d108ac81e6415320963029e8259c262a07b1019d833742286) (ReplayFast.packedGroup 0 0xe17))))
def a2 : List (Nat × Nat) := [(85,0x6ee2be83f01f00cc06002e416c0a204302000fa07902e01640a004d024810808203801b80d406002d0110058010007), (155,0x2920f806002e416808003e81e40d004101c00dc06a014), (156,0x14907c030016c08003f81e40d004101c00dc06a016), (161,0x3c41ae0d5060026410a07902c8104070035), (194,0xf106b835418009903e81e40b20500260104070035), (425,0xfc07883341800b405802b414809c046010406a02c), (494,0x3f81f00f107083601ae0d506683201800b905b02d01520a2050027012c092044021010007f03e81e40d0060028013409204101c00d4060014), (496,0x7e03c41c20dd06a83001680b0056829011808003e81e409a04402080d4058020), (505,0x37715f42980cc05101f40a004f026811008404101d008804200c), (507,0xc445a70510278076022), (516,0xf806703201800b904001fc0fa07903401780a004f024811808804101c00d401c008), (532,0xe0607d03901b40cc04d), (570,0xa083f010007d03d01d00d803c), (575,0x64c310969c1740b6051027806c022), (629,0x3f81f00f107083601ae0d506002e416c0b4054828814009c04b025412408804202000fc07d03c81a00c0056028013409204101c00d4060014), (673,0x1fc0f807883841ae0d506002e416c0b4054828013809604a824811008404001f80fa07903001640a004902080e006a014), (721,0xa4830010004101e00e0060020), (739,0xa4830010004101e00e006000f), (763,0x78835c1aa0c004c81f40f205902080e006a028), (843,0x1fc0f807083601ae0d5068030017209f04c825410e08003e81e40d006002b0104070035), (901,0xfe07e03e01e20e106d03601ae0d506803341800b605a02c01520a004e0248114088043821010007f03e01e40ec06803001640a004902080f807003701a8050010005), (909,0x7f03e01c20de06c035c1aa0d005c828012c09504382000fa07903401800ac050024811006a008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1330736851ec13f20a9704e88012c107607c301268033c009a0ac3067f81f64011e083d0a21803b407d2051f0734829bc0652117301bc8044c060e10a5002780282011f0ac304df82a5c107600cf037381c640ff2075904fc8253c13a20a8906d7817c410461429075a814140a0e08f90a078205c099a04c30276821cc0232087f04d58383c117e01ef00fa808140402140908948295c0aaa07ab028b8236c01d2088d07b083d341cd208cd0468824540222013b00b18023c02620159048e838fa009b0ecf03e1826fc152e083b00678093413f2094f082e80c0407b603e9019781f64266213e70a85820f2009714f304fc80154129e09bf04e882a24294a14d300d582a5c03520ecf00d084114033603b10099839b428f60ecd0769831f4009608e5002681d3c0e0607b903668050c1e52031706f083dec060e02fd01f480b540f7a0161008c82f0c178e11f104cf8259409ce0f9104c5814241742088502668213c17620bab046882a741529016183de823fc05fa031703da83b4c0f96025b0076826fc152e07c9043b8239413a209f904a78058409d204e3027381efc05b20184816ac217c0f6a07cb012d803b4152e07c9036681c0c10ee08e504fc831f413a20a8902638530409d204e3027381efc23e208f905e38344c030a096707b380b54153204a1008e84e9c093e00d5012784cc2030b07cb097b81e72028714f30a5283b4c00aa14d300d483b3c009a07cb076681ed401da01ab04df82a5c0f9206cd03818012c13f20c7d04a782744151201a108228066c076201330736851ec10ba105d018083f7c1fba03b501f48529c02860d81022c84e9c275e00d5026582b9c23e2011505e38479c1a25014383de823fc1256085d03da81f2c04b600ed03e481b340f72070303a7821dc18fa0143028484ebc190a04e3022b8093c0b1a07bf0998809d4122a0a2f03b68031c04fa13dc80a1c1ef40f6a06cd038182394099a04cb04a2847c400b20c948026c53cc294a0ed30a69806a400aa0ecd04fc8253c137e09d10544806ac152e0ecf00d084114033603b107368050c1e52031706f083dec060e02fd01f481b1400aa14f304df8534c035201a104a784114294a0e6d04fc8274415120143079483dec07d20de1017e80c1c062e004b047283b4c1d9a0ecf00d58066c07620133034b8013411fe04eb0a218491c0232142a8026c013429e614d300d480154129e01a10822852941cda09f904df8274415120143079483784060e004b07678508c025a01848026c529429a601ab00998066c29e601a101d8827e41da601a9002a8253c208a0e6d04df82744151201430794837841ef603e9034b80bf4060e031700258239418fa0ecd0767851ec298204e300268150c07ba01848026c2264025a08f90a12822ba009714a50a79827e429a601ab04df831f41da601a9002a83b34129e09d1054482a5c1d9e01a108228066c076201330736851ec0bee074f038181ee40d9a07b503e5803b40e1607bd002583ca41bc20f7b018380bf407d2004d008c82f0c178e11f104cf8259409ce0f9104c5814241742088502668213c17620bab046882a74150e0ae68026c0bf4060e09f904a7826fc13a20a89079480c5c10be07bd047f81ed41da607cb012d803b4152e07c9036681c0c18fa016102748138c09ce07bf08f882f1c1a8a0d13002680b66062e085f04a78259c06a20f6708e283a741d2a11c305b280b6c15ca119280b0c217c0f7a08ff03da81f2c04b600ed036681ee40e06074f02848519c099a048b02338250408c60465025c8262c0f7e0c8704428245402c20131009d80a0402ca08d480b0c23fc1136089d043982ccc02c6027f016c8054c04ea0201014d83afc059d004b8385853cc294a0ed3002a8534c03520ecf02fb81f2c1d9a07b500d5826fc152e07c904fc831f4129e09d1054480684208a019b01d8804cc1cda147b082e80c041fbe0fdd01f48529c0096050909d78321409c6093d049c8093c25be1331006a8036c01b2078301c780cc41669004b842e81ef411fe07b5076981f2c04b600ed04df82a5c0f9206cd03dc81c0c0e9e09f9063e8253c13a20a8902668132c135611f105e3835141a26016106c08045c274e08e104418080c01aa131305738091c021e011500b18020c010a00af00aa80d040096092300338304a02c307bd047f81ed40f96025b007681db40f7e0a4906bd82514022a027d00b08225c11a90a4980348018c0f3a09fd84b6826660aae106684a2c096c01da0d7b09668045404fa0161044a8235628160ae683b6c048c0262013b016d80a0415ce02750166c0a7402ff02cf00bf80b320e1714d300d4853cc00aa0ecd0767817dc0f6a14a5076981f2c04b600ed00d5826fc152e07c9036681c0c13f20c7d04a782744151201a108228066c076201330736839e4298204e902718139c0f7e08f901da83ca410be031706f080c1c05fa09ab08f882f1c1a8a0d130385804ac288a0b6504b380d4420ce0a990a1080354274d070b8a608138c0f7e08f90274839e40f9607b5007682a5c0f9202d50026c1e7411b6004c816ac39e4152e09f904b383d9c15320e9509d3804ec1cd5004d83df823e40f6a07cb012d803b40f72074f03ce851140442088d066e846a4024202d9016a80b7c05c6089505738024402f2027505e6803541246024b012381e0c1826033b002640ed6137e030101da83f7a0bef14f30a5283b4c29a601a9002a83b3413f2094f04df82744151201ab054b83b3c0342104500cd80ec41cda0143079480c5c1bc20f7b018380bf407d205f70362c1c2c11fe08f9036241c2e1cda09f904e882a241e52085f00d582a5c0de6072303af81ffc17160e97042883cfc178e0d1306a281f7c1092025b00768066c0266070b040e8046410fe074b074a83d9c28ce07b10271820a419ba02d90171837cc1799074b809d80a041be60bd68385c39b413f209d1054483ca410be01ab054b81bcc0e46075f03ff82e2c1d2e0851079f82f1c1a260d4503ef8212404b600ed063e804cc0e15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14a700d48417407d2092b049683b341c320ecf00d084114033603b10099839b411de04cd026584f4c009a08f306c0804bc274e135706de81d740e4206ef07ed8206c10a200ab05e44013e120a08ff040d40136049a0e1909d484e2c12ba09c90983852241036020509874012e00aa14d300d4853cc1d9e01a104a784114294a01ab00cd80ec4137e) (ReplayFast.packedGroup 1 0x23e29c601308026c093429a6004b0a52853cc137e01ab027285304009e0dad002a8253c0602))))
def a3 : List (Nat × Nat) := [(37,0x78835418009903c8164082038), (38,0xff06b83541a00c004c82140fa07902c8104070035), (39,0x7803300a2049), (71,0x7c03201800b904302000fa0790340140092046022010406e03500b0038010007), (191,0xbf03f810007f03d01d809e03e), (194,0x3f81680ae04001d80bc04f01b80d0060029), (358,0x2fc0fe04001fc0fa07603a813c07c03d), (474,0x3841b00d706a834019a09904281800a8018), (933,0x14907c030010808003c81d80d004402080f807003500a0030010005), (1130,0x5e029814007c033018008003e81e40ec06802e014009a04402080f807000c), (1186,0x3e01980c005b02000fe07d03c81a00b8050026811008203801b80c004c016), (1228,0x78833c1760b0057829811c02e), (1278,0x3c419e0bb05802bc14c02e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25b007684944295e127f053d829fc06a209c30233c085c2839020187d8820ac02aa011908da808f404860d3f08a9849340f3500678271813a409ca084708058453c24fa079707b38032c09420aa90998401961c32152d04988139c135604e302748139413e2094f04df8019c120a04e50271838642a5a04e908de8139c13e2094f04df80194115e082b04398096c01da125108ac829fc1532078e8032c13a409ca0e19090a8217c09ca0e1904a783ec410e60155011e808dc047e0e95009883d9c0f6614470598822340432006508ac82b9c01220e9d03cd80344070611dc80aac386404560fb508a94019e12620e1904138211c2016025b0076821cc22b2079704e48396c0a8a0a9904b180e2c111e096701c181ebc0442150306674013629a601a90a79801541d9a004b070c83b3c294a01ab00cd80684076209bf0099851ec10ba105d018080fa40222004f002681f1c0e9e070303dc81b340f6a006703e58096c01da015503e481324295207bf06658084c25a2023d017080a1c047e0d6901678233411a20ae7013a823b40b0e0af3024b8116405a90155807681f1c0f7a0e1904a7828e4047a0287012082b9c2a4a00d506c081e0a00cf14d300d4853cc00aa0ecd0767801340f6a06cd03dc81c0c0e9e004b03e385294035601a1008881ef40602085d070c8253c033603b104df804cc28f60dad03e4828e4046a006704bf8262413d607bf00aa808041b02045903c18522c1b750201870c828e4047a0103044a841cc047e02b500fa8013c05aa013900988092c048e10b5075e405560f7a07c703e4807d401aa00db03c180ce419ce0457057c404e628920ae7008180a8401d608d106244023e098604cb08f84019e29a601a90a79801541d9a0ecf002681ed4294a09bf06d681f240356019b00d080ec400960e19008881ef4026607c7051c808f42892023f012080ad403ea04e5036681ee40e06074f00278253c060214a707ee824ac125a085d0822839b428f60c7d028481334099609ab08f882f1c1a8a0d130a8881e74011e0d8100958045c0f06138f098d8035411060891012382b9c0546015505f6803b40b62092104868019c1681008f816a804c40f7e0063809483852009b14d3002585294035201ab00d0853cc0222004f002a8253c137e03010a538417407d20fdd07ef83b341d9e104500cd80ec402660e6d0a3d8013400c601610100825dc12fe098904f58023c1b02045906dd80d0408ce013903ee84b1c0f090139870c804e40992049702c38323426620287006583a3c09d70a3b03c74119e108e12c703cd404e61092084500a1820a2011f01610027821741c32008f0264804e40e0e075103ee81f840da207cf03ea8332c047a0241011f80b542a460c05045d80cc41d2600d1099c84eb403f608830a768070207bb0275012a833e205ab086f0091804c20273092b0496804e405aa025b00768050c07ba0253092d82964166e118700fe8443a07bb0c8d099880a1c01a200cb059b81e3c076b01fd08034050e01da025b070c8050a05ab0e1908f0820ac10de08890091804c4047e0beb011583ed400d2021b0a0e81eca011f060b004784dac04a615188100c51ec294a0e6d0a69806ac026601a10a79826fc033603b100d480154129e104507678012c1d9a105d018083f7c07d2004d003180444009e14a707ee838640402012b022c84ebc0992060b03ef82124108a0d0502838096c01da082902748456a040309bf063e80fa40602006300b08013c125a0e1904a780804099214a9081284a14275e0c850274824f41272058702dd816f41f8e09ab016a81f740fc207d50a9180b6611120123094640b561c320139016a8096c258a1331093f8032c1386128e816ac24ac125a11e10879821bc20ca151308c3404e61fb608270423821bc02460139009840806011e08ee80b0c38641036081d040f81f4c04b600ed0a548204c028712c5092d8332a022309f101da4018e125a085d01268018c009e008500888050c08b2016109d781274092e0dbb02518284c163605bf064940586010a024d026484db427a6144304234050e00c6008500278033c049a0e19005581c1c0ea207dd03f081b440f9e0a3900fa848b4047a02b5014380904047e089504668234415ce11270648804c402a602bf0721806d4054e0af30a908048c13d607d48055c38642886084703b081c94100206f705c6828e403ea14ad091682f241d2e024100728225410a20d1d08c240216103e144303e94018e13e2152a8026c0154129e14f304df8534c035603010a53806a41fba105d0495824b41d9a004b070c83b3c034210450a528066c076201330736851ec09ca0dad0a608013c009a075f039181ffc0de60b8b03ef84dfc108a081d05e483a5c10de08510055836040256045903cc8032c2036118700fd8220c1122023d011a82fb4010a0de70a45801a400c61185080181ec41182097d04b78256c21920de88055c1c8c0ebe137f043782074108a004f049583864011e08ef04bb8262413d6082909a18048c0262013b011f82fac166e022b07da8461c00d201fd03d881e64200e108900688441c15cd008f840e821141c3204cd089b81e6412ba09c906738115c25fd004d8a698012c294a14f304df806ac09ca14c10027836b400aa094f01808529c0352105d01f483b341c320ecf00d084114033603b10099851ec049a004d04f58023c1b02045906dd80d04067e0c93026684e2c26661357040d4023e019e024d0027821741c32008f038381d440fba06d103e781f4c0faa1311051c807d4245a011100da806f4047a02b5011f80a9c119a0ae70098823c41d95008f806780934009e092b042e8386401560111004783f6c26220a3900fa852b4245a01b500de80904259600eb0072822541156000f00ab804be10f60c068047c033c049a004f070c8215c10aa008f041384c44147214ad00da806f4259600eb0072838e2011f08890047404461c32089b0437848b41fb500ab8495824b40db60f6d078d84c6410260d450047c048c011d) (ReplayFast.packedGroup 3 0x19e0f5e0c91007483b2200cb004d0a69806a429e6005507668012c1c3201a104a784114294a01ab00cd80ec4137e01330736827c4098e14c1063e8139409d204e30273854b4237a093106f083dec060e02fd0477826ac00ca07dd03f084df4248e07d506658084c047a0237011f8019c02560455008c84a341a7e089107b84019e10e60e9507b381e7c288e088d08ac82b9c01220785006880e0c13920545084e40196294a14d300d5853cc137e019b00d080ec4009609f10263806a41cda0133070c8013400aa0ecd0a60854b41ef608ef01f48253c1bc202fd0183831f409ca04e30274846f409ce10450a3d801940256012d022a8019c0402))
def a4 : List (Nat × Nat) := [(38,0xd706a830013208503c8164082038), (49,0x7f838419e0af027012408e007), (50,0x1ae0d5066830013207902c8104070035), (51,0x1f00f006002e415c08003e81e40ec070034010406e035), (66,0xfe07c03301800b604001f40f20680260104070035), (71,0xb260e106e83541680a204f0248114034), (85,0x3f81f00f0066030014409204502000fa079034014009a04402080e006e035), (136,0x1c20d806b835419a09904281800a8018), (151,0x4540b404b01d0078038012), (156,0xbe05001f80c004001f40e806c026810808203c01c00dc060022009002800c004), (161,0x3e01e00c005b02000fe07903881a009e04101c00dc06a016), (170,0xb803f81e00e106f830016c0a904382000fc071034014009e041), (176,0x7f03e01e00e106c035c1980c005b028010007c03c81a00c004c02080e006a016), (362,0xa403200d00500278124088007), (364,0x3c019c07f03c81c40d005e0278124060007), (474,0x5e02b415208503881b409a02c), (494,0x5e026813207c02d016408003f81e40e806801e00e807003601a8088028012), (563,0x1fc0c005b02c015e0a604f02380fe071037810406e02e), (629,0x2e00f006702b010007f03881a006002c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xecf00d08253c208a14a500d58066c076209bf0099839b428f6006500338006c14c606d3038381d440fba07e1036881f4c1bc20f7b018380bf407d200850264852a40faa0ccb011e8449c008a0119092382f0c133e0965027382f1c234a0e3b05bf847340785004583ee838640fc209bf0a5481f541996023f011e8298c062e004f04a7802440196078504e48011401e21447008083c0c12ce0f67023284532008b07dd070c81f84137e14a903ea8332c047e0237011e8298c062e085f03e981f3c0ea206d300278253c020a0895044d842d41d2a013107b3804840f3e0b3101ad83a7418ba097709238142424a60fbd062b8011423a100918573841cc0b7e14468042c1f741c3207df06368033c147201f5011e80ad4050e02a709ce82b9a003700670a698012c00ca004f0026806a429e600550766838641d9e01a104a784114294a01ab00cd80ec4137e013307368024411e6012b0096802ac295205bb02cf817dc07d2032701838217c010a0161008c8045c1f62025b0076804ec047a0287011d8090c25520ae7064682244119a009b092d802d4115a001b046b8300410f60cc9036f404ee1f6200ed042f8386404560aff08c3828ec16de0217010781e3c0dbe071303aa829fc0f4e013b01a8822f423250085870c802120157012d0766838641d9e09bf025a8080412620f7b01838145c07d2008581268033c0b6200848048c019c29a6004b00328013c009a01a90a79801541d9a0e1900d08253c208a14a500d58066c076209bf0099839b428f6045502a1813242952059f018380bf40b7603e90193817dc1262085f0055805840122082b036f81fd40e260755012d803b402aa023d014384aa415ce0c8d044d82334013e125b07de838ba02ab082b00768096c0eaa071303fa81b7c10be0e19059b808ac15fe118705b7807cc042e020f03c7829fc0f4e035107b38464c117a013b0439821fc0a3d013b812d83004147a108f004a809240166027d064640246137e03b10766852a40bee085f04a784114009e09310055805841c320091012d803b402860ccb0968849e4115a0241011f82254113608cd04688072c0262001b00b380714038201588048c217c12620e1904a7840340ec20725040081bdc171a087305e483a5c10a2013b011e808dc046a023f07de8379c24b20e95009880104008e09c907b381ecc288e0b31093280864111a035b08c28024418ba0e9d0460825bc13560383051b404ee201a087f043983864129e0b3701158461c02aa0fb500fe8086c0f36128503d9845541392097f07b3803bc1d2a013b05eb82b9c008e0c3280b0c38640e2206db040f805841026025b00768332c25a21279011e8233411a206c580e581a5e1bce0e3c8055c02ac010905f7870c830ac157600ed094d8332c03a601cb011e8425415cd05bb84df852a41c320f7b0195830ac2a5a0abb06128398c0285059f8a69806a429e6005507668253c294a01ab00cd80684076209bf009983784294e0329061582aec07d2014282a1c013c1c320ecf04a7826fc096a0931018b837841ef6030701f48182c1a0a0137042481d7c0e4607ff03798207417160829012d803b417920e97066584b4424f20851011e8226c112201cb06f384b22096b0c2b061682a8c01da14ac822ac013c1d9a0e1904a7826fc1b7a06f103ae81c840ffa06ef040d8211c157a100b042882f2404b600ed042f80c5c1bc20f7b0439821fc060e03e90a2181d2c108a0e9500988132429520f67041381ebc04420f61044684794119a08d101ad83a7412ee05090274844fc19b900678a698012c00ca004f0026806a429e600550766838640342094f0822852940356019b01d8826fc02660e6d0272836b400ce0a63036981f740fbe07d3018b837841ef600cf0916828e40b3e02fd044d808f4050e023f057383244202a05990923812d402320e948033c529429e609bf06d68534c009600650027801341c32005500d483b3c0342094f0822806ac033603b10099839b400ce012b009680804060e0455049880c5c1ef6059f028b80934019e12cb0115832e41472078d07bc8272410ca00a10089839a41f7e094107e04145e11e60b8b03af81c8c0de6081d074b804641f55045584df836b408aa14c302dd40806025a004f070c8253c137e0de10194845b4185a0aa301f480934245a0a39008c8224426020b708096c206c0232100a8033c529429e609bf06d68139429a6004b00328013c009a005500d483b3c0342094f0822806ac033603b10099839b400ce012d018380bf40402032702a1825dc131209eb01f4816ec10be0931002783864129e05170241804dc1716082903af81c8c0ffe06f3074b821441e7e0bc706a2817dc047e0e9507b380bdc209207b082fbc24c420a20fb50a7781ec2026f004f070c80934019e0137096582cdc04560a39066b808641ef207a50439816fe1d2a0f66828bc16ec1262004f070c82ad40972094702cc8145c1716082903af81c8c0ffe06f3040e83a5c10a20f3f05e38351417860e95043f808fc0e96022b07da803bc28a905bb870c830b41546024d0067816c625960a3882a1c0c9c07d2030704df836b409ca004f070c8253c18fa104102848519c099a048b025c816640baa045504988251c12820fb3028b82e2c0ebe072303ff81bcc103a0e97089b821440f320f3f04e48512c178e098b06a282f0c110a051f83a583a520a2f01370a1f8226c1d2904558a18830b2040314a507368534c035201ab0099853cc033601a101d880154129e104500258013400ca004f0033804b4060e09bf06d6838641d9e0f7b06cb830b428620a3901268033c2989012d84df836b409ca0e1904a78378406520f290849830b41f8a0eb70a1882a8c07d2095701268033c26220c390284852b4245a0a3900fa8510c036a01bd04c4827ac01d600e50077803a4112a02b501438090402ae02a7060782aec157e0c91009f8249c27c603988033c26fc1b5a0ecf04a782114157a100b018b837841ef6087301838167c026e0e9507b3841d400cd) (ReplayFast.packedGroup 2 0x2870120808fc008a011905e182f1c00ca00eb080a82b3411a20a9d0690401960e9e11a705bc82ecc0f720ae7008280364119a0acd05d58267c134211de8022c1ef40d9a070303678011401d61015007481e741ece0e9508398351401b20cfa8022c2b9c020a0895044d8054c1d2a029f0a4a8373a0037004d0a69806a429e6005507668012c1c32))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa39011e80a1c048215248033c1f2c0f8e04e90271849e40f7d004583a78469c16f20bb303e382414153e06cd038181b3c1c3204e506d6853040f9207bd051c807d4047a) (ReplayFast.packedGroup 0 0x2161c32))))
def a5 : List (Nat × Nat) := [(13,0xd706a830013207902c8104070035), (34,0x7f83e01e00e106c035c1aa0c005a02a41440a004e025812408804202000f2068030015809204101c00dc068014), (50,0x5930a003001680a204e02000fa04101f00e0068030), (51,0x7f03c01c20df06b82d010007603400f8068030), (66,0x7c03c01980c004001fc0fa07903881a00a004d0220104070037), (150,0x1e00cc04201c0092045), (155,0xfc07c03c01ae0ce06603001720b4054825811008704001f40f2071034012408804101c00dc06a014), (651,0xfc066028812408a04201f0092045), (843,0x140060025810005a02b010407003701a807803801800b8048014006), (866,0x50018009604001fc0be056027810407003701a807803801800b8048014006)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66f0310804cc28f60649000d839fc0fd207b7076681f340082066703f1823fc0096085f018b837841ef60f59073d80bf407d20119003481fb4027207f100788096c099214a903f28084c009a04e908eb81e8414e2096701a883d9c08ca0e95065480b6c14b5004d833b826fc0fd207cd0078852a40fe2025b042f839ec02320317047f8191c1cfe094f0338819cc0cfa067b094282c6c12ee097f04c480134047e0131074a8467c1d39004d83f881fb40fca0213009281a6c0d0a0669012d81a441d4a06a103458217c1cf60119032b81a540c320317030f824ac11fe0cdf073f8253c0d46067f032a8198419961187076d8317c112608e7031a81e1c03fa063903d0818b406a20f67031583a7408ca0e95032d837b41952028100c4839d401fa0c8d06648189c146e038903278094c013e014101bf816e40d1e064b033180132027307ed042f839ec023207e9018b823fc1cfe09bf0272836b40fde024d00aa828e4027208dd03f281e8402c30463070a40556050e023f013a83a540277059906e7404e60fda07e904df836b40fde01f5018b832e414720fb5076d81e1c114e07a1010d83edc12ce035101cb8130c14a205d5061c401a607d207e9018b839fc129e09bf04fc82a5c1da607ef03f881c6c197e025b027180b8c050207e5074a833741ece07a08025c534c003614a500d4806ac026601a10a798066c0762005503f4801040fc608ff076681f340c8e0ecf03db8190c129e09bf03378188428f60a93082e80c041fbe0fdd01f48529c009607f1003481fb401e204c90a5481f940426013b076d844bc02720cd8809dc21741cf60287011f8323405aa045907f7404e6225e1485082d40496197e01f50090c0a1c1db500f183f681fc40fde060b065f807d41a0a0287017f83b6a00d3085d073d80c0411fe07cd04df827e4152e09d103f7832fc056e027d014080a1400d20e43028484ebc09c60e81016a81f9200d307ef03e68096c10ba0e7b047f839fc129e0069004281e1c12ba0d8104c5804c412da086b078a81e82010b02030661401a60fde085d073d823fc129e07e504448048c05aa0cc906c08052400cf0cc303c34012e0c3a03e9034a82a4c0602061b042e839ec0fc608ff03338337c0fd20e7f03248253c0d4609bf0338819fc0ce60655033e8198415c604e506d681a2c0fda067b034e81fbc049a01f5034681a040096089704538224c11ce08dd0471818b40c7207a1031a81e1c12ba033906c08339c0c4e0657022b82be401c2064b07078390c0cee0c390284825dc13d6066903f28048c05aa065b014080594047e0beb0a6f832fc04ea0157076d801a40c9e069f02cc80504043610890315837a40d26066303438174c06fe004d834c84232009707e904df82b8c0fda07e306d681fbc03ea024d0272821741cf60301047f839fc129e0a39014380904046a023f013a8166400960131016a804a40fca04bd04f581424099a0c8102448054c0f0e088506734012e0fde07ed01808253c137e0d81022c81e1c26ae00dd0a458390c1b7605088020c3b340f9a0ecf03db81b54129e104504df827c4298201110022831f409d204e3027382a4c209e07f108de81f941bc20f7b07ac8096c11f202fd01f4826ac008207ef088f81fb423ae07a105388259c06a2106707b382a641436078706548238c083e12788020c23e40fe2025b03db839fc049a0cbf0171809ec05020cdd03d08259c1ece0a99074a81e1c10ca0e4c800dc015429a601a90a7983b3c294a01ab00cd80684076209bf0099839b428f6004b070c8006c10720719037381f0c120a0041041e801342982008505618217c19fe006703ec8462409920e6300768142413d6082300a18332c042612d10612808f405c20d690466823440d2d008584df85304107a0ecf03e1820e4129e105d018080f6c07d2032f03ec8515c27ce0017041d8050c225a006584f58208a009b083d041c83864137e0cd1002682b0c19fe11890939849442481004d84a7826fc20ba030101ed80cbc27ce004784db8439200830839048283b3c0f8606e7038c81fe40eb20e1904a784114076209bf00228205c009a085f067f81f6400ce04c90898817b41c52097704bf8262416360823027681384010a0091011e80904008203e90032803c20083023f04958217c1072090503748253c060e02fd01938503c13560873008c83ef4026200410023804940f260df7017b841240f5500f186f3813240bda0b1b0276838a41046113104c4825fc12ee092b04df80114102e032f04a1803c401de00e903d580e74072e0a2502af8176c1f72049702e88046c02030a0f0799403c612560817037381c641a560ae7008280344112a08cd019883e8c281e0c1b008c8055c02a6013d0815401961c32024d0067852b4245a12cb003282344060e00ab85908003a01230839037482cdc230e0a3900fe842fc0f2500858495820e4120a06e904a780ca406560307017e8250c281e09ab08d8821cc212e0fbd01154019e19fe07d904958217c102e0839048281f0c0dce071903fc81d641c32094f041d8338c049a00cf0a56848b4147200e9044d808f4056a07ab009c80d441386006501f480ca4212e030707de40196047202870965809d410c20ace8026c26fc008a0817037483b3c129e0f29082e80c0407b603e9019781f6427ce10e504db852c41072090503e1838642756083b04f580934245a0a3908148224426010045869b813ec2981001b80258386400aa14d300d4853cc1d9e01a104a784114294a01ab00cd80ec4137e0133073683b34009a001b03e381b3c0e9e070303dc81b340f6a0a9f04828217c062e0de107bd80c1c05fa03e9002281f2c04b600ed0033853040f7a008500958046417860bc7003281f24295207bf08ad8332c042612d100e98072c047a02e101678234415ce08ed0579401960f8e0e19051c808f400c9008583de838640f6a07cb012d803b400ce0317042f81f1c120a094f04df802140f9214a9094281efc12ee0ccb0968808fc11360e95065280d6405ed) (ReplayFast.packedGroup 2 0x8328025c3b340fae07e7041a803b4129e09bf09c081f040dc6104507b581b9417820d45019480cac1276031b0878852dc1ae608330091852a41041001b802a8253c29e609bf0a6980684033601ab00d483b3c003603eb082e801040fd20f7b054940106017e1269054f4006e00aa14d300d4853cc1d9e064304a7852940356019b00d080ec4137e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8d100b180944168a0aee8034c253c137e032906478012a009b0ecd03eb83b4c106a025b04e8827e4129e09bf09c081f040fce00bb04af8262c111e004b01f48510c2306) (ReplayFast.packedGroup 0 0x4fc4cc4119a))))
def a6 : List (Nat × Nat) := [(13,0xd506002640f2059), (32,0x3601680a004c822010807902a0104072018), (34,0x3fc1c20d806a8334140060), (35,0x1be0d605b025c10a007), (37,0x7f03841b00d706a03001700b0054826410c08504001d80c005402480e003000e), (38,0x1e20e106c035c1a80cd06002a413208604282000f20680300150092018), (50,0xe106b03440ac04e), (51,0x5f01f80c005602000fa0790360170080035), (52,0x7f03841b00d706a03401800b805802a413208604282000ec06002a0124070018), (66,0x17c07e02000fa07902e013406a02d), (72,0xb804001fe0fd07803681ac0d5050027813209204382000d00560280134082030), (79,0xa083e01980c004001fc0f207203601a80d006602e014009e04d021010407803a01c00dc06a022010804801800a), (85,0x2500a80420110070030015009002800c004), (128,0x1da0e10688314108044), (144,0x5e41e008003881b80d8068), (146,0x7c03c010007f03e81e40e206e034013406e035), (157,0x7f83781ae0d506302580ee056), (176,0x3fc1c20d706782bc10e04e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ed038f821041b4604d3029c84bbc1f35014b83bc81f14049a145b00a581e5202cb09d3049581de41a8e006f03d68359c1f2d014b83e2800dc106e06ed038f8459429320143829e8206201fb077904de81c7c0dda0f53052f81f140876143904208408c2925001b8a5281de4097e000904de81c7c1cda06ed07a98297c0f8a147b04058066c106e0c4703ed802e40dd6071d03ad81fec171e0f3f05e38351402660ab905e080c0415ee0fdd002c8529c07ca006902798006c107e0eb304828239c18e600b70119803f404c20c21074480ba4015e0841020c83fdc1b4605e10858815840ab60fb90117829641836104c807ec1de40dd6071d038f81d6c0ff60b8f079f82f1c0dda0bc103ed802e4107e08e70639808cc15720229007e821041fee05ef060d8368c20a60d8507d6804de07f60794807ec20fc15720779037581c740e3e075b03fd82e3c1e7e0bc7037682f040fb600b90473831cc0466022906288389404f204f3002c80c041ea60cbf0644828e4197201f902cc820640f2a09e7022983be413960eff0779811dc279e034704b6812040826036b07868024e260a05dc800dc529428f6080b00cd820dc026606ed037581c740e3e0e6d03ad81fec171e0f3f05e3835140fb600b905e081de400b20f530004826f4097e0ab901808529c00d204f3000d80f940be6055100498098401fa02ed011380ba410820c7307fb802dc1b4600af008dc10640bc100fd82a8827b40be609d3027981f6c0ef20059069882d9c1412052302ca8286426f20c73005b802bc057200f1820c8177a0127080b037681bac0e3a071f03ad81fec171e0f3f05e38351401720bc103bc8016400d203e5055c80c04106e09bd00788239c18e60279004983fdc2901009383bc802e411ce0c730049809e40aa209ed02f98274c106e04f3055c81bb40e3e0841065f832240b3205df02f2810c4082e0413086f81eb4110e021909d18536c0252096f0a3e812f41b720b2b045d80cc4090a0a27026a851fc0b6900f182f98274c106e04f301f280c040dda071f04de834c416ce00f1029a83fdc219e0fcd02918285c1c01006984058209411f200688078c21040be609d303bc802e4106e071f038e81bb40dd60bc903fd81d6c101604f304f6815441a620b6705048148c12220a05050181654142e0a19025e84de409060c73013c832fc191205df02f28095c086204130545816d41176095b019880a4c052a04d50877820641722140906a58427a00d30ab903bc8202c104a1317009184e9417d613c9001780b540f2a0055822c8012e12ba1002800dc1bac0e3a071f03ad81fec171e0f3f05e381bb417820ab903bc81f6c1a8a0441021a810fc11ca0ed50a6c853dc0466001b041f824140096004d853484142009704f303bc81f6c0bbe059902ca849141672112b03d64006e09e6077903ed815440bbe059902ca84914001f0b39093840026294a14d300d4806ac0266019b00d0853cc137e03b1002a8253c003607e7037181c54105a0ecd03eb802ec001e085f049580c5c1bc20f7308d680cac0f8203e9085780024282a08bb0025820d404b600ed0a21820cc1caa14a9070c820c4104212d10665849e4028608cd011e81b12009703e903e083dcc062e07e7005d8253c137e0ae30a64820c411de083304f8827ac102a0119009b4003e29a601a1000d81f9c035214f3002a8066c105a0ecd03eb802ec129e104507b581b8c0dca14a500d580ec4137e0133073683ca41782138103e0801341c32083104828003c106a025b0076801a4106614a9041084c9c1996023d011d808dc15ce015504e18012c07d212c500b28050a00d30ecd03eb81f9c01da025b0418802ec129e09bf0a21839a407d20afb053780454047a00af08f3832e421f20fe503c84003e29a601a1000d852941cda01a900d5804cc29e6019b01d880154105a004d0418824140fce0e1904a7826fc208a06e5079484e040f8206e307b582f041d9a07d7005d8351428f604e5007880fa400d208150007853240bda12850262834141042132700918046c064e00fd011e808ec046e023f016a805540296025b00768050c258a0ae700b2c21a41561014b8372820b4299204cf04df8482c1b460e11020e8090c0bda0d0504108131409ca083103fb81c54241a059502c8852d40bc20f2501248158c20c20ab500bd8242c1e5a014b00c582fdc03aa08cd098440556260607a880a4c20840dca01fb00fe805240f220b0b00bd838440273021903d4403f610620fb50911803f20237097f041882414129e138103e080cbc062a00fd011a808fc05aa011b0673836ec0f2200cb80658522a01fb0831059b8461c03fa009f887181e42001f14d300d08006c294a01ab0099853cc137e005500d48253c208a0e6d037283ca42702019b01d8820b4009a083104828139400d20815007880fa40fce0e1903e0821741d9a07d7005d81c540dc6130d04198027c019e14ad00fa828e4245a00eb007280ad4259608d101508003c036a0c068034c257c00d100f18a798534c033601a1000d820b409ca14a50736806a40356013301d880154009a083104828253c137e1045037283ca4270206e307b582f041d9a07d706a281f9c0652032b049d824d406360315003482054013e14c902f684a1418620d0504c482084264e10f1009182fb4166e118700fe82c2c0f21009f8a6980684003614a500d5804cc29e609bf002a806a4129e1045073681b941e52138100cd80ec4105a004d04188241409ca0935003482054060607e7070c81f041d9a07d7005d84c341066136d0067853141471006983f38386413e20e210284820cc1c8613508026c253c137e1045037283ca4270207c1037183dac178207e7076681f5c01760d4503fb81c540eae09f904e883b4c106a025b007680134102a08ff003480fa428860833072a817e429521285066c814141042132702748139c135604d10091822fc15020a7908bd80874043e1009052a814ec0a560535060d8143c0f220f2b04708032c1f0e0883048a8027c15cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbc903fd81d6c160e12ed00f88032401be0257012e843fa01fb077904de81c7c0dda0f53052f81f140dd6071d03ad81fec171e0f3f05e38217c1a260037041b83dec07ca0d99017e80c1c2936031704958311c0fb600b906a28274c0be600fd00b28029422ca081900b38093428b60b0700a581e541d5e02ed029e8258c1f2a0e1a80b3c17cc13a6) (ReplayFast.packedGroup 1 0x297049107dc81194156900c9841f8239c0f8a00b9037681c7c15fe02290064821040bde0da30269839f42152108502e6403260f8a071f038e81bb40dd6))))
def a7 : List (Nat × Nat) := [(4,0x6002640f2059), (7,0xf1073038019e0be05b02a014408603000dc05c029), (13,0x1fe0e006a82a013208603c81640a8018), (37,0x1aa0c40568290132085), (38,0x5c01fe0f007783800f20710340140082030), (42,0x1aa0ad052026410a045), (52,0x3801aa0ce06402a013208603401800700350130058010007), (73,0x1fe0f607703981c80de05f02ec14407e), (79,0xfd07603681a80a904f02140a802c), (100,0x5e02e013407f83e01e00e006a83341820b4051027813808003c81a00c005001b80a4048014), (101,0x2580a905282140e204d02080d406002d), (120,0x8003fc1ec0ee06f03040fc03f), (126,0x7f83c41c00d806a83041500a204c821c0f20680300158092018), (141,0x8003fc1f40ee06f03040fc03f), (155,0x1fa0e006082f40c002c), (156,0x1a80ae03881bc0a804f), (161,0x1e20ed07002b40c004c), (164,0x14e07f83f41c20d706a03381600a404c824811807103681800a8050026811808a00e), (165,0x7f83f41ea0ea06c035c1aa0a204b025410e056), (170,0x25c0d405701c40a804f02080dc01c007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x213010a828e4230e077303b28229c206207628058c006c208a002f00b28066c02660009082f812fc137a0a5f0a52839b4163209d304fc82a5c0c0204e902718139c09be0a89028283ad41e5204cd02658417406020fdf04d580f9c07ca14a70251802c40ed207b503ef81f4c0fc20877017384d840f0a095d01fa84b7c18ce07df03c28257406f6038b01c7814dc127a13b48058c3ca420ba03e70300826f413f205050265826ac1d6a0a97058c802c404ce01c1043b807141cce02e703d881d7c0e46082909a184dfc18ce01230a3584e8c11be079880e2c478410561065044484e8c11b208df00f8407060efa02e703bf402c61e52105d01f280f9c099609ab0300826f4038208770a8a802c40e0606cd08f881efc0f960bc7073382f04195e14f704448048c18ce13a30a358237c0f0500b1843b83ca4038a084903af81c8c1052134309bf8096c024600590a3782f8c274a0df1005840716099604cd0300827e413a601d50472807142a5201f508f08096c289d01d5843b8132c135604cd07948075423c20e67065f84a5c056e0c670042851ac272101d5843b8016403aa0893046c8237c03e2025b065f809e404fa0be100578048c25f6146b086d407c60f3607b30633851aa03ab0c73013c832fc03a7082b083284f7a038b024d043b83ca411ca152908f08399c26e6129680e0c0f94099a101d0300827e413a609bd03b381df40efe132503b981dc41fe2025b065f821bc024602b7014284ef428ba00850633850240ec6144f0a354059602660009082f812fc137a0a5f0a5282b8c26e205f506d68011413120c3902668130c0996016503b481b4c0f6a07dd03ef81f4c151608e701768070202cb14a50004817d4187204cb02618133426e2097707f982624097e09bd002282b8c009e0dad06b08066c0266105f052f839b425d2016504968417406020a8b04d58529c03a6017b00e2821dc2a2a0189038181b3423e207bf03e48239c178e0a3906bb82f0203a709bd0133851ac03a60189047380bb40ebe072304148547426fd01d383be84ee40ec501c58027826f402f608770a8a8062411ce01c107d68549c28d6079880e0c093403ea136d051c83ac4088d01898a8f8239411be146b03cb405ee137a077d09e884ee402cf146b03b14059614ce0abd054f82aec185a12f3047380bb4046612248017c006c0012105f025f826f414be10450a52851ec1b8206d903a981c340fe606d703b7829840f7607d105e38417406020fdf07ee80444178203e50a538200c005e0811012d8052c04de026b00f6807a403ce01e5040682c6413a609f9054b818040af604e90259814140af2080f08bd806b4099a0205076380a2c05120c1680a5c20440db206d7038683704178e076f069d803040fa214f7073381e8c01fa080d048183d0a01fb06d9058c827e4152e0601026f81414101e04cd026580b9c197e0d3d04d580adc07ea00c9804281e2a005f0803036b81b640e1a0dc105e382f040ede0d3b03dd8030414c209bd05718358426e205f506d682034100a129d04bf826241872080f00f48239c049a02ed0a4184afc2a2d001b825f80024137a14a50736851ec1016071f03768066c1ea60837000d80f8c15ee0f7b055c4006e294a04bf0004826f40e3e0e6d037683d4c14be07c50a3d8202c03360837062381f6c017206eb038e81d6c0ff60b8f079f82f1c1a8a013303bc8006c1086002f042f80c5c1b320f7b068980c1c05fa03e5001b803f4103200c9041f8476c120a08e705a58527404f202330420832341aaa0c5f0115839f409a602530412829fc0f5a021702318279c1bc609c508c782c7c09ea0399056e826ac023b09e502e540326294a147b0405804cc0e3e0e6d037683d4c0336083703e281bac0e3a075b03fd82e3c1e7e0bc706a2802e4062e085f0689803f4001203e504958210c04b604bf00648476c05ce014a807ec1de4006e092b042f823fc10fe011908b282f5c1d2a0d47003781eb41ace0a728064c52940ef207c5037581c740e3e0e6d03ad81fec171e0f3f05e381bb410be0d13001b8002407ca092b04218096c0172147b0405835140336083707a9804cc097e09bd0064821040bf600fd00b282064029609f30269814e41696027906468094c215205c906ef80fec08620795043e82f4c023a0b3b062d8127c08ee0a27056e8121412de05b3071d81ae409ea0f3080b2c21040bf60779001b802e40dda071f008c845941f0a0b4706a3832340f2a07ad0129814ec07f614a080a5c21040bf609d303bc800dc1086080b037681bac0e3a071f073681d6c0ff60b8f079f82f1c1a8a081904f98134c0a720e4702be845ec142a052304878280413fe0583022882aac0b920ddf062d811dc0b6603fb020082214052e029903ca83c44168e020b05e98306402560f9e807ec21040bf6077903e2800dc017206ed037581c740e3e075b03fd82e3c1e7e0bc706a2810ec27f21023013c84594191a0819012983f4a0193077903e2800dc125600b901268516c293a0cbf03ca823641f0a07ad008c8027612ce00698a4f82062005f14a50004812fc0e3e0e6d037683d4c28f6080b00cd820dc188e07db000d8210c04b6077904de8297c0f8a00b9037581c740eb607fb05c783cfc178e0d45009982ae417820301057b83f7400b214a701f2801a429ee0e6703d68271412da002f041f8476c120a08e70639809e4016e008901198325c191a00b1057e808ac10820253004d802741836021707fb8296420a609ab061d84302005f030103bc81f6c0dda071f04de827b41f92098b040c824e412ba079505a3800bc11be00b70044842b4015e0841097d817ec1d22103d02234006e294a0779025f80024137a071f073681bb41ea60a5f03e2851ec1016019b041b8311c0fb600b9037581c740eb607fb05c783cfc178e0d4500998006c10be092b018b836641ef6149b068980c1c05fa03e5001b803f4107e090505a5809e4014a023308b28206401920269061083a240142084102008368c09a60d850913814c40295) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20184ae8382408ae100280eac25740716038f010280d1c0a960a070510830da038b09bd052f841140d8e076703bf81dec14ce025b048280ba420ba030107ef83f74022203e503b8807140efa0ff706ad829f40bfa04c904d5825fc131209eb058d854640ee604e908198161c258a11d7049e8238c2412076480e2c1dec05d2025b064b80494050e) (ReplayFast.packedGroup 1 0x83e099a04c30265826ac041607030366847c40f8e07bd05e38239c1472121d05e04082e125a12e9012684f1427aa03f509b080804277e13c1058f80dec03a9))))
def a8 : List (Nat × Nat) := [(13,0x3801aa09903c81640a8018), (23,0x35c1aa0a804c822010c07902c8150090018), (52,0x78838015a0a004702200c004c), (78,0xf107002bc15a0a0044021c0c004c), (88,0x3c41ae0d5054026411008603c81640a8018), (100,0x5f01f80c805602000fa07902e0134090035), (126,0xf807883841b00d706a83201820af050027812407f03c81a00c004d024010006e035), (142,0x7e83d01d80dc05e02ec15607c), (165,0xfe07c03841b00d706a83201820b6054028013c09203c81a00c004d02400d402c007), (178,0xff070835c1aa0a804c824811008603c8164092018), (179,0x10006082f81760a80500100058028), (189,0x8003f01e00dd066030417c0bb05c82a013208003c81a00b8028), (196,0x10007803381820be05d82a014008604281c00d004901c00dc052016), (224,0x1fc0fc05402040f2028), (226,0x3f81e00e106c035c1aa0c1054026411008603c81a00c005402480dc050018), (233,0x3f81c20df06702a010c07e034012407003701800a402c007), (234,0x3f01e00cc05f02f01760b605a02c015a0aa051024810a07d02680dc06a02c), (248,0x2000fe07083741aa0c105d828012408a03f010005c02c), (256,0xfc07803541980bc05802b414809904281f409a02c), (261,0x7f03f01f00f006d03541980c105d82d81680b00540288138099049021410007d03c81a00b805001b80d4052008), (263,0xfe07e03e01e00e106e83541980c105b02d01600a80510278132092045021810a08003e81e40d005001c00dc052008)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e70035808cc05da01650a4e8200c008a08108060c1dbc137a0b19054b83b4c0c0204e70407820441d6a02e70a4e8200c11ca08d9007e81e8a000f001b0a3d8001c028a105d00e28252c018101c5800480f6428f60cb100cd81f42028b0a6100cd82b0a018304bf0004826f414be147b00178529420ba030101f280f64065e00c100f5807a41012080d0868826dc163100c18974851ec005e04bf0004826f4294a014500cd84f9c21ca09b7058c85304107208170473831cc046601650060820ea02cb02ed051c4051610ba12e90a3d800bc097e00090a5281c340dae07bb04048375c032a10d104db82c64101a08e70639809e425da080f0060c17f41935002f83bb8066c0edd0007800d812fc001209bd0a52839b428f6002f04c2825c41306094b060e83ba418fa0a7d09b8830b41856013301738001c1b6e090504738051414c603d9018c828fc065a0a9f04c680bf401820f5304ac8255c133a00b101198294c15be12af0029801841e0a0abe80a2c3ba41b6e08e701738252c2132109b04de802f4022e098d04d18263c132a06bf04cd84044065a03e501ef82a7c197e027900934045e1dd200bd06db8239c183a090504a58260c12f20971043c826141ea6095904cb8255c133a00b1011984bcc18e6006b036784abc194200310548803ee07f2038e8058c28ec04560abb010b83bc2000f098509b88252c185609bd053e830b405ce0c7d07748307413060979043c82c640c0204e902718139c1d6a0505080e83644099a04cb00038298c07b20319051f80cb4153e098d018380304049a136107a982a4412ae0d110757802c411ca08d90716402c612ae094b054882a7c15760c2d07748307413060971043c82b142826003b095783e2c02460889010280a84055a02b3056f83c7402ee0061055f845ec0735000786c88252c09c60abb060e8407409ce04e90300830ac185a02e7084c83adc1f8a109b07748260c10f2098504de802f404b600b104c68268c131e06bf080880cb407ca03d901ef81c14049a0cbf0171809e40502028300938225c113e089307398001c01f612af008c800dc026201590037805a4015300a9068f403ee050a0281015b83b64024602d509bd845ec043e0cc9008b85024027a02a1015480a2418e10007814180a0404fa02e3035f830ac04b600bd074580514255e01190098805641f0a013d00b48001c1dd600fb068f405160246146e8093c3adc14a60c7305e2402c612960c2b012d83ba4017a0d91027182aec183a101d0273813a40c020c2d04c1825e412e2087904c2826f41ea60957005880b4c05ae02dd05918049c07be0305019683094063214f5097d802bc00b212af043f8046402a60205010182a4407f2038a8093c02f4185a02e7054f84d84024d00b186158096c0c0202e704de8337401620abf01ec810541a0e0399035a84472024f0a91061682a7c049a02e704de80b9405a602e3097984bc4197e0d9f047280f9416aa044307c583abc022302050150402c618560cdd055f853d425f60d1f05728084c07360aed06b383f42005f001b025f80024137a14a50736851ec208a0a5f082f800bc0266016500588049c0ed20a63036981ed40fba07e1043b8030420ba0fdd00888241411ce02e901f281f4c1f5a07850a2f8548c24de079f00a281f7c1ab60a7d02fe8132415ba09ab04f582c6c1a7a07d5027484a22028b095d04738241401820877051c84f0c0466023f0801801b408b214d48093c02c400361045001780594026604bf0004826f414be14a500e28049c14fa09eb00a282af4153e0c2b055d84bcc031308e708af40516003614a5025f80024024e05fd026482c6c09ce04e904de829f412fe12f504f58262411520ebb06ad800bc0266104500b2802c4038a0a5f09748417c1cda092d082e80c041fbe1033056e80f94294e1519049e854540b0e015d0a8f8051405d201d308f040516125a015d04d584ba4028a07cb03df8096c25160d3d00c2405162a3e092d00a2807f40452028701198323418e611e080aec23941a7a13c080a2c21dc044e151e8093c5294001204bf000d800bc0266104500b2802c4038a09bd052f839b402560127079482af4153e0c2d061584bcc11ce025b013c808cc25da0a3902ff83ad40db9012b86538211c025302ed04244049e005e00b10a52812fc00360111002780024137a03010a53804cc208a016500e2821dc14be12e9082f8049c0f92084903af81c8c108a081d09bf8399c11ce0fad063981ec40f32023304e28257414760d8b04144049e005e00b10a52812fc00360111002780024137a03010a538417407ca0fdd07ef804cc208a016500e28297c25d2019b082f818841cda147b009382624114e09c504e5810f418fa050706828141409d215150a8f84edc099a04cb098f804ac226d0127802780f940602085d043b84ba4137a020f01008049c2a2a07bf03a781c0c0f7206cd03e381f2c11ce0a39012d80a1c04660d77013a82d2c00da13cb01278092c048e0c4b002d8125c147a0459085a4049e137a087701f28013c041e02010180824b410ba12e9033881984049a13d500c480574090604df024e8126c08ae058d048a82814140e0a2d058882b441e4a0129009383e341e5e08f507ed81b7c0e260755066b8051411ce0e2680c4c0c04137a08bb04ad8517c066213b701ff82b5a02bb03e509748093427aa068d066f826f410ee004f0107808040cee06a3030e81a540cce0301030d824b40d3a0649033f8190c0c5e066f0339819f41356020b00ae81a0403aa0b1b02828546409d204a30258812bc12fe06790336812740d26065d049e8115c08b2062702c68195c140a0a07051682ce41e4e054b034c818ac0cc6021500c48239c044f0fad090f408560cd2068b03508191c086a0431097d82c7c13be065303268193c0c760567031981a1c0c2501d581f2810e4086601d48100c27ac190501d589748093427aa004f043b807541f5a08df0a8f4075625d2024d09ea84edc03aa020101bd84f04277d020f849684ba4041d) (ReplayFast.packedGroup 2 0x871001b8030404de02630135807b403d201e700f282034163209d304fc82a5c1da606010785815ec09d204e302738137c0af2080f075a8141422f6080504d58200c099a0205059e83b1c019e00df0a3982bc40f46088b0028c014425c500c183b7826f40182080d0473801ac046600fd0407829f41b5a09eb04088071619960804807ec1dbc101a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x771026680b8c0506087f008c833741506076500fa8037e26e614728060c25241256085f0499824c4097e000904de852941cda147b03a981c340fe606d703b781eec1bae) (ReplayFast.packedGroup 0 0x1d382748138c09ce04df03be807040efe0eb50282840740ee609ab01268096c192e))))
def a9 : List (Nat × Nat) := [(3,0x6a82a013208603c81640a8018), (23,0x1ac0c805401e40b2028), (40,0x1fc0ae05401fc0f205e02c813c07003701780a401c008), (84,0x2fc0fe03f81f40ec06e02f00dc04e017), (88,0x2e00f006b834019408e043021010007f03881a00a0030), (96,0x3e01c20d706a82d015009c04c821c0f205902400e006e014), (111,0x8003f01f00f106f83681a00cc06082ec1600af050027011008704201fc0fa07903a01c00d005e02e013406e035), (125,0x6082d41600ad055029011802c), (126,0x1f00f007083601aa0c805402800fa079034018009003801b80d4048008), (136,0x17c07e03b410007d03a017009a03c), (139,0x1e00d706082a0144099049022410c08003f81e40d0037), (147,0x2c904a015008a04302100d003801b80d4060029), (148,0x1fc0fc04081f80f2071), (149,0xfe07e03c0102079), (162,0x1ac0c804302100f2059), (174,0x4001e00da06082f014009c0490228062029), (178,0xb803c00fa07903881a009a030), (196,0x4a41e007f03c81c409e029), (226,0x2e00f006703200fe07903881a0090030), (233,0x4001fc0fc07c03c41c20df06c035c1aa0d006082e41600a80500270132092045022010e08403c81a00c004901b80d4050005), (256,0x3841b80d806b833c140060)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6d03a981c340fe606d703dd820241bae0bc900ca821c4006e0b73075482dd416f600890137809ac03da01e900f380794101a0b1904e9827e4152e060102bd815e4101e0eb502828200c099a04c302658081401fa081100e8845ec1d8e028d014580a3c0512109f042882e6c170e0b93079b82e0417460b7d04cf82ddc02f70baf05da822c4175100fd84078203413f2060104e9815e4040a1079086381e8c11b200710156802140542078b0067851d20113147b006f800bc097e000904de8252414be07bb03868217c0dae0dd7001b821c425d209330a52805ec101a08e7052980224046600fd0407829f41d7605fd0264822a412fe098904f58200c16360805069a83554102204ed02708411c1f4614bb00fe82cda01fb080d04de803f402ca05ff075a8200a02f7147b006f800bc097e000904de8252414be07bb03868217c0dae0dd7001b821c4101201950974845dc12560933049885294163209d304fc82a5c0c02080f075a81414049a04c302658057407ca017b019780c1c03a60811017385274192e08e5046c809ec0f46146305834074e0f76024d097484d9c0f160601083c851d429fe006e80bdc09340012060104fc8274c28f6070d042f81b5c1bae0037043882524125609330498826f4184a093f01898262c135611c301fa805ec102202e70a4e8399c11ca0d3d03d1405ee0012060104fc8274c294a0b1904de851ec20f214610037852ec2899015d84de8297c06520d63018384e6201bf04bf0004826f412920a5f08bb824ac126609310a52839b428f60de107bd80bf407ce03e5006f81da40fa207b500998066c02ba07dd04738074c14fa0dad02fe8132413d607e1058d81f5405d204e700bd4074e0ed214a5073680024097e03e50a3d81f440f6a013300cd805740fba08e703e781b440ea2070701f380bf41256085f0499824c4137a07df06368083c05da07e100e981f4c03ea0165015a80a1c04660c8905a583a6404b2003909238340412ca04e7071d8390c08660b1a80e9c1da40fba08e7026385304040204e703ea805ee2496124680aec1da410ee02fd018380c5c125609330498826f4163209f9054b83b4c0c0204e3027381f7c0fc20eb5028284074248e02e703e98122c006e087f008c807ac17ae0e95064484fa4096d00df8004826f41ef603e501f3825241bc202fd0183812fc14be11770499824c4294a0e6d0060804cc02f600df010a8356c14fa0ebb06d6817f4099208a904bf8262413d60b1b02748139c15ba015d00e981f1c0f9607bf012d80ba4030a0d5501098484c1a7901d38499824c415ba015d04958089c045e02e90499824c415ba015d04958089c045e023f012d826ac207e01d308ca83eb404ba027901198323404520253060d8377a04bb09310499826ac12560b4b074c800ec255a0df708b3408fe2102115f0409408be207e100b040d800dc22ca0a528113c40fc201a081f0a02800dc22c901d38498824cc1356092b081f80934045e1367012d84edc03a609df06884085601be14a50004812fc137a0949052f83dec1bc202fd018380f9c07ca00c10099805ec1256103f00cd80c5c22ee085f0736808540e9e070303dc81b340f8e07c904828239c05da022703e58096c04ba07bd00b280b84050e0233011f809d41646006d0123832bc1ace005b04b38271405ee0463023283a540f7e0ca9071a8084c25f60c68812ec1f2c04b607c701768239c0d9a07030499824c413e20d3702638530418fa043d0100813a409ce07bf08f8806141aaa021305e38259c05c20287011a80b441c2e098b013a80a74276e029b06914089e0f8e0905036681c0c062e092b0499824c4137a05f50022830e4293607bd02458023c02ca0ab505e3808fc21a60e94810ac5294001204bf017e80c1c07ce03e50060804cc02f6092b081f825241266093104de839b4041e012b010a8093426ce022701178323404f202870840807ac20160237847380592045f084708068207c11ce003707de828e2044f024d0495834dc098e14c1021e8080409ce13b7070b8259c2782022706468527404f20037059184ab2044f08470415847540f65020f8495840fc03360133000480f9407ce02fd018380c5c12660931025f826f4294a0e6d02fa81394008a0c390a4d8130c091609ab0545812e40b32022701348099c28d6022f0107813f2045f02ed09b381e5a044f092b0499824c403a60215837e8083e11ce084480e9c24c4126609ab0495840fc049a136706488514c04f2146b0840807ac22cd00df8a5280024097e09bd04a48297c1ef60de1017e80c1c07ce03e50060804cc02f6092b081f8066c12660931073682c6413f20a9707698180409d204e302738137c1d6a0505080e826ac01be02670a398083c03a607ca8107c0b9c105207b109978014203a704cd0495840fc201a081f04248074c02321068806fc24c4126609ab0300827e413a6092b081f8037c0f9607bf012d8082c195e096708e282c7c28e611c308cc8239401da037b057280e7405a614348105c096c1c6e01f181698337201bf09310499826ac0c0209f90495840fc01be075f039181ffc0de6081d05c583a5c10a20f3f05e382f0c006e116506da83a6c28e607b0806fc13341262093304d58180413f2092b081f8093426ce01d3012d8325c04f20b230840807ac255a1473006f807d4289d01eb881f804641f0900df81268274c125600de80e9c24ac207e0933049885404201a081f00f8800dc22ca0e3680bdc24cc126209bd03b38074c0ef6090500bd8356c14fa0dad02fe8132413d6077f058d81dcc04b602e902748139c042611d7056e81d941a7a08e9092f405ee03a6077b0482824ac204203e504a4826f40efa02ed00bd81dfc04b60c97014180a1c19720c5f03b181d9413960967070b81dc410fe011900fa8049402a602130721807560402077280bdc1dec0efa02ed0499824c4137a05f50022830e4293604cd0261826ac1516017a80e9c24ac204203e504a4824cc126209bd058c8274c13f20a9707698180403a5) (ReplayFast.packedGroup 2 0x601075a8205c125609f904de814140996140f043f80464098604cd04a48297c0f860a97041d8093413a60b19081f845dc1266093106b0803f404ce14650a3a80cbc060e1458807ec13bc102e08ff041d809340c0209f904e984d840f26147500678543428120e0e8044c12fc001209bd04a48297c25d2147b006f800bc1256085f0499824c4294a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x92b081f84ba422ee0933049882c6413a609f9054b8180410760eb5028280934102e04c302658503c006e015d01f2803f4107a02e70a4e832fc11ca01eb0a328390201fb) (ReplayFast.packedGroup 0 0x2bb0793074c851a201fb09bd04a48297c0f86))))
def a10 : List (Nat × Nat) := [(68,0x1c20d5054026410e07902c812006e018), (111,0xe106b835415009904381e40b2018), (126,0xf107083601ac0d506082a013208703c81a00c005602480dc052018), (174,0x9403841ac0d506082a013208704201e40d005601a80c0058029), (189,0x1740b4a57d0510278138022), (234,0xe106e03601ae0a8050018009c028), (245,0x5e415008403c81a009a04901a80a4028005), (248,0x12907f037c10007f03b013c06e02f), (261,0x7f037c15008003f81e40d004f01b80bc052008), (279,0x78033015008403801a009203801a80c0052014), (283,0xb803c00fa07903881a009a029)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1d01f1829841e420315088081f440dae070d038783704178e06d905e08202c1a0a0805075a8200c101a09cf012e8204405d20213012d80a04101e04c906b8808fc0d560b1a8140c1f4404b6080d017480f8c139e0c1d00fa804941db606af056c83624047602350354834342229025d840583ad41006080d038781b64137a0dad061c8203c098604cb0176809341356136d056a4079e101a03e304e78202410160c1d04de817d40bfe025d018b83c1c0f7601e703e883c7c06aa08fd07a0810dc0d4a03cb01bb8473c0b36026985068149a04bb080b02fe8203c0bea08110610817fc101a03e304e781c340e1e0dc105e382024183a06d7036c826f414c20bc1088081f4403ce07bb077e80cf4100610f10481807d41e821217059b4079e101605fd0407817d410220c2102ff820341012024d065f84dd4050e0f4104518079a040b0009006080f8c139e147b00d480674101214a50405830740e1e06d9025f826f41cda0b1904fc82a5c1da606010271814141ac6080f040883ad4099a04cb0a5d81abc0d4a06ad0401834a404ba0d2f01b8815ec0af20a11050f8081422c60f5102a4409760db2070f026f8139c135604e30402813a40c0209f901f18273c183a09bd013482984062e0f0703dd809740fa20355056380f4c04f709d70224409a609c6080502748180413f203e304e7830740e1e06d904de80c04220207d1012e81eec18ee033d01df827740891025d84088096c101e024d065f84dcc042b02e30107c33740f4500c18a3d806a4033a0809060e81b5c0e1a002d025f80024294a076f00608203403d208e700f6808cc041e085f06eb8294c28da07ba8107c1dbc0e1a070f06e082f1c183a06d7036c8298417821101068c81f4203db080d0405826f403ce0eb506828200c100a016506658203c1b5a081080f3c2034101605f50610817f41022080f0665828e4100a05c30401403060352147b03b781b5c0db2070f038682f24033a08090a528202c183a07f303a980084005a04bf0004826f41cda0b1904e9827e4152e0ed30300813a409c604e7026f81414101e0811075a82014099a04cb04018046416ee0b7d05c083cdc17260b8700f2800bc28da147b00d481c340dae14a50004812fc005a002100ce820240ede09d30405827e4137a0a97076981804163204e9026f8203c102204e3040281414099a0eb5040181fcc1cda0753036c81c3c179204e702658046416ee0b7d05c083cdc17260b8700f2800bc10be0dd70014800940f76145106b180f9407b200c103e84079605ce02630135807b403d201e700f2828d40af60205011183b1c0337028d00bdc0a2c0512014b887582e6a0233017b05b9400be0e1e080b058c8137c0c0209bd04fc81414099606d9076982044183a0a61088081f4404b60a97040780b9c09c60805027481dbc14ba07a3058f81b5c0e1a0dc105e382f041d6a080302738274c29ee0d6f056c8052c0f750007825f80024137a14a50a3d8006c000e094f04e780f8c1d9e1045082e80ca406560307017e800bc12620cff07bd8250c127e0313007e804cc033607c303ec8503c01720873084b8083c10720215053e83aec0bfa04c904f58205c16360823008c821fc1f7a022705e6820f405d2021306688461c223a0edd03c94085610720905043981f64017209bd041d8093405da025d013483ad4102e0ce3008c821fc042a0fbd076d82f4417ae015700b4c04c413d601690411409a60bea05ff091e4097610720905043980a1c19720793070b8205c0232087f05e74083e137a0f7b019480bf420ba140f043981f0c1262030704fc82a5c0c020f8106b1820ec1d6a0885006780934102e01cf80508046417a900fd84a780024137a04bf01f180cac005e0943019480bf4139e14a50a3d803f41a5e037901b9807a4101a09f9030083e041d6a1229051a403f6129e000901f1851ec1d9e07bb04e7826f4097e032b00178250c0e1a085f036b8375c212e0f7b04048065419fe07d1005c80c4c127e0931019480bf4294a00fd04068083c14fa05fd0264827ac1636080500e78089c102202e9011fc2044101a07d101148314c1dba12fb03c5808e611c612788114c23a424f5022782fe842f2041f080d03dd80bf4060e03e304e78253c137a080f012680bb4041e0eb504018240c03ea0215011382c6c045209eb06ab8110c15aa0805027084f6c07fa081100508084c04720eda8114c033c299a0b368113c130c26da0d56810ac141426da0d628107c203405da07bb0126817d40bfe0ca3013d80284019e00dd07a181e2c11520903054c8200a01fb094f000480f8c28f60ecf03dd8273c137a04bf0195800bc1286070d042f81b5c1bae1097067f81f4401720f7b0404824c4065202fd01838529413f20a9703008203c1d6a050506b180934100604cd0a5d8033c01420b3d013d807d429960ca28017c002407c6105d07678273c129e04bf04de852941cda147b07d082a7c14c20f2900a2822a413f209f104f5804cc0de20ecd055182aec005e0dad02fe81324163600fd04748238c1dba0a90807ec13a4185602e905318096c2a5a1279097d8314a005f0a6304de830b405da01f50017830ac04b60213009283b6c0bfe02b50170803f4163604e9088e805741a3d01d382748298c1856025b0a968356402bb12fb0222403f6185a02ed0126850c418fe009187578110a01130873043784aba005f0c2d00fa80bb4049a09bd02fa830e4099a143109aa851e415210007800d812fc0012147b00038252422ee00df001781f44033607d88017c51ec01be002f025f80024137a0949052f845dc1256093304988529425d2008900998066c207e07c3007e820e4120a08e700ae820ec14fa0ebb02fe8132412fe098904f58205c163612f504118503c02320a53097c808cc065e0d550189820f409c2104701338024202bb0839047382524137a024d017680574102e0d370a60801140bfe083d08c483a1c19a212c508ca81e4c14fe01d184e58385a02bb083901768239c1256016507d6808cc02b9) (ReplayFast.packedGroup 3 0x496018201e7068282014139e03e3011f80974102202130174830741e0e07bb075a84a741006070f036c8096c024a0d7107a0811140886080f013681aa40d4e01f5076d80ad405c20c7f016581ac41635012584088096c101a021301748202c1d6a08030357808a4024a06ab064d8203a04bb0c1d078381eec2936025c811fc202c1d6a09bd068284a741006080d01f18273c0e1a070f06e082f1c183a06d7036c8298417821101079081f44062a023f03dd80cf421e20281040880ba402ba023b00f68317c230e08e9047381e8c187e078a80aec096c1af6015d005740a0606021371061c836ec098604930637408fe137a))
def a11 : List (Nat × Nat) := [(3,0x1aa09903c81640a8018), (23,0x3c41b00d706a83201820a804c82180f20680300120070016), (68,0x28813c09c0430210092009), (72,0x8003041700b005001f408003d), (96,0x1aa0a804c81e40b2019), (126,0xe106a82a413209203c8164090018), (140,0xba057d0510278138022), (146,0x1e00e106c035c1aa0c8060828814009903c81c40d006002c815809003801b8080032016), (165,0x1b141b407203501980c805a), (174,0x26c10007f03041700b605802800fe07901c00dc04c016), (180,0x14807083581a20c803781a00ac0500258124088008), (189,0x36283680fe07d03d81980c805a), (205,0x1b141b407f03e81ec0cc064), (231,0xb404201d009a04901e00e006a02400a0030010005), (232,0x38419a0c1056828011c088), (233,0x8003f81e00e106f835c1820b805b02c01440a004302100fa07903881a009e030), (242,0xd8a10007f03f01e20da06802c00fe07d03c81a40bc05c02c813c09a029), (243,0x2020f006c03541900c1054828813207903401800ac04801c0080032016), (246,0x17007803601ae0d506403041320790340180090030), (258,0x1e20d504c81e40b2019), (263,0x5f81fc0df06402b810007f03b013c090037), (266,0x5e41fc0df06402b810007f03b013c090037), (275,0x7f83f41c20df06082e01600a004f027012408a), (276,0x3f81e008003f81d80e206802f013c082037), (284,0x3f81e008003f81d80e206802f013c07c02d), (287,0x10007803601ae0d5064030415209904301e40d006002400e0032016), (302,0x4001fe0f006b83541900c105c02c013208703c81a00c0048), (308,0x3e01e00e9073032014a068), (317,0x80030417c0bb05c02cc1600a0)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb00d0806a4294a082f00048505c0dca0e6d038b83d4c20be07d703ba802f403560b190271820841da6083502748180413f209d3037183dac1a8a0aa509938005c05d602e704198343c00a207a8800bc0024294a00070005806840dca0717073683d4c105e01ab00d48505c20be07d704e9818041da608350099827e40eea06e307b582f04002e03e504de82a9418ea07c1002c802f4163204e30410823e404b604e906a281fdc0e2a0757010581ea4004a0d0f0986809d404f210d905a38008400dd0025802c802f404b60ed50472803b425aa010d0169802dc03060d2b01248094425cd000b800380024137a14a50a3d830741016080702608068c032e080900128203400160d4100f481dbc21ba03e3019480cac1276031705304002e28f6002504068001c100e01a30a528202c00120c1d00cb8202420be07d100c8813040e1a070f06e082f1c0dae06d904de8002c139e03e3019480cac06360317053082f0418ea093b049a81eec21e200b9001383414100a08fd0444800a41022015d0174808ec19960fb504748239c11c607a306b1811140886078b04f883b1407fa080309bb8203a0053147b0a5280024137a000704038065c1012080b02608064403460c1d082f80094001609cf01f180cac06360329018b82984126a0c7503dd81f440dae070d038783704178e06d905e0824ec21e2002706828201405f6080d09b8827c4100600290a5d80bb420b2080e8014c02e4101a09bd0017823a4005206b70962400be101a08fd022283ae408320fd703d1400a6101a08fd038781b64137a14b304748105c23a614b5007184da4101d002783e8802e4101a080b02fa817fc1842081106468096c04fa00af06bd803e41e8208fd0a554002e28f6002504068001c100e01a30a528202c00120c1d00cb8202420be07d100c8813040e1a070f06e082f1c0dae06d904de81dbc11ce002706828201400520bc1018b8002c235a032b061c81eec07ca0811017484b120053147b001282034294a000904de8001c100e019704048202c098201a300c88009c1a0a0805047e81dbc11ce0c1d082f81f44017a070f036c831cc04660ccb040884dc4187209f1040180594101e0d5b082c8133c151614bb0a5a852ca004f080d03b78239c10160c1d082f81f44017a070d038783704178e06d7036c826f40bea05ff06108204404b60275013c80a1c18e60a3b05e082014001602008012c51ec000e080700d18529410160009060e8065c1012105f03e8813040e1a070f06e082f1c0dae06d904de82c6413a609f907698180409d204e3028282044100a000b053082f04004a026f060f8009c07c6113508708446c06e2057b0111800a2004f147b0004826f4294a080b026083074000e080700d18065c1012060104fc8141400160a61063a81eec004a0c1f0137809c4163204e3040281b5c0e1a070f06e082f1c0db20bc1044483b4c102204e904e98417c0fa20e6d03b7834ec00b201e9051a815ec0446002f00138202c0c0209bd04fc81414163204df04e98201c0e1e06d906878203c03760071026e8256c13660d8d077f401c6101e06d9036b81c340e1e0dc105e381dbc1a76053d029f81e2c0077135d0725400be00b2025b007682394223a02d3016b80b7c00e20d7b005a83b64013208a10730400a6137a032b06b18479c05ae111c8012c51ec294a080b00038201c032e0809000481304163204e3040281b5c0e1a070f06e082f1c0db209bd00d18180413f20505000582f0411120a61060e8417c0fa20ed304088096c09ce04e904e9806441cda002509c080f8c226a07bb019480cac21c214bb005f803b4126a031b087883bfc02ba02f9016b809f4223a0ae509108084c1485000b8403830740dae070f03868217c1256031706f08375c235a000b06d94009628f6000704038068c294a080b000483074032e0809082f81f440ede00bd036c81b5c0e1a070f06e082f1c1a7604c1058c8138c100a0ed30408813a40c0209f904e980644137a0e6d053082f0418ea0059044481eec002e03e5096a8009405ce080f06878009e00a207a28012c0f940ede00bd036c81b5c0e1a070f06e082f1c1a760811012d8202c137a0cb50105809e40f460b47003781e2c0043003b04ae8363c1dfd0017805e8417c137a032b06b180c6c29ed00078004826f4294a147b025f8001c0346019700d0820241b8206d9038681c3c0dae0c1d04058417c178e00fd052f81f440ede00df097482f04002e080d00f48239c18e6023300f64005e28f6000700d08068c294a080b000483074032e0809082f81f44137a070f007e8037c14c20fdf036b81c341b820bc7036c82f04002e0fdd025f8297c25d2076f05e481fcc0ea6018d073682c6413a609f9054b83b4c0c02002f02748138c09be05050407820441d6a080502658200c023201e508484001e097e000904de852941cda147b000380094005a01a900108009c0052019d036c81c3c183a080b040480304139e03e3010282034024a026f01398098c04d60d2f00f480dcc03ee0eb506828200c100a129d00f38298420ee0c2708ec8451c10fe07d103d1852e411ba088d022282fd419d501e7840583ad410060c1d01f18273c06e2070f036c826f4200a093701a080ce403ce07bb097a81e2c1ab6111106b8807ec294501f7860e8273c07c60d2f00f480dcc06e20809038781b640bea05fd04088079c14c2031708ec8451c06b2094703e881e8c194a0f170274807d605ae0cf680f3c203c06021005049e80d04067e033903dd8324c0f1604cd00fb8037601ba0b3c8092c06a428f60205040680024018203e304e780674101214a5040581b5c0e1a0029001380084005a04bf04de839b403ce0eb506828200c100a129d011f8217c1bae087f012e8204405d2012503e8807d41a0e028183d1809b611ba0fa880fac0d54062e085f040680f8c139e0c1d035781a9411d211cf01bb807b417ee0a0d0447835b2024b01a90a3d80814101a14a50004826f4033a08090405812fc1cda002d00108009c0249) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6e504de82a9417820c75063981f0404f212ec800bc001c001601a100d485294105e00090a0b81b941cda071707a98417c0fae06e307b583514035609bd058c8274c13f20ed303008138c0a0a083504108096c00420aa505e08005c18ea1327089a8048c07c607c1005f803b4065610e1018d843c41ae50021849580c5c1bc211ad0a1d4005e000e) (ReplayFast.packedGroup 0 0x25801283dcc062e11ad03e08009e006e149c8012c1dd411ce00bd038b83dac0dc6))))
def a12 : List (Nat × Nat) := [(3,0x6a82640f2059), (5,0x4c81e40b2048), (11,0x7882640f2059), (16,0x3841ba0d806b8350140099044021c0a8018), (18,0x3e01b00d706a03041500a004c822010007f03e81e40ec071034015007003701800a4030008), (19,0x1f00a804001fc0fa07903400e006e03501800a4010005), (29,0xfc05402000fa079036017007003501680a404c008), (110,0x7e02d010007d03a01b00b803801a80b4048014), (250,0x13707f02000fe076038817806e02f), (310,0x1e008003881a00a004f0178080018008), (320,0x78032015c08003881a00a004f0240080018008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72b039c83cf417960d3b05e482e9c1e76073707fd801b419d207350030830f4146e0df702cb81094072e03ed051280f2c0abe0fb9018f806a618b610108071c1b040df606f9039481cac0e720f3d05e581b0c178207450396807a40e6e0e1900618241c0e760f3b03a083ca4089a0c55039f84afc0e62088906e183c2408e205a5022e811840c0a052509608160c141a0a09007181ccc061a0cef00d0c17141c4500e383a08316c0b6e06c3036081cb40df606f9039481cac0e720f3d05e5834ec0e6e0e1903a283dd40e5e095d04e080e240b8a00d1072d8127c020604f70215812940173023d0991402d6000e0aeb06e1802e41cda0743040581fac0e3e06ed05c781d6c0e3a06eb03fd81de4005a019d00d1821d413ee02f3047283cec1e7e082f095982f1c01c6085f04958117c1e260d130a3b8310408e2051d02b582064089e087f005a8210c0c1200c703e2805241b92006b0018800fc0f2a04050882825bc01f20d0b002e81eb418c2016d862e8464a029307eb0086809e4255211688063c1de410ea00030953402d60dd6071d038f81d6c0ff60b8f079f82f1c0dda085f0689821fc0ade056b02b982f241e76077903f58239405e609f703a1821d41b86104b02f5823dc108213f30a4781f140f2a00b500a4804341592010500818223c111a088b080a8441c018e00d909fa81eb4233210c280a4c1e540bd6084102b7815ac0ae6077904728372400d6003f00a48223c12de0b6b073280e22029309f708258117c0ef213f5007c81de40dda071f08df80174018207ac805ac1e5413ee104b028a8117c0e3a071f03ad81fec171e0f3f05e381bb41e76077903f5823940e86087506e1825cc016a010d056480414111a110703d680e5c1ce2013584a183d6c1e5500b584b981e540ef207eb047281d0c10ea06eb037683724016a00f988b08346a01c7071d038f81d6c0ff60b8f079f82f1c101606ed079d84acc105e077903f58239405e609f703a1821d40dd60dc3055c82f04089a0f09062a844cc1aa2047102b9815ac0ade0825098b8118401f200e304218182429ae103903d6823dc026a0f75044181f1415920b6b01868161400d60103062683b7a026b082f0226827dc0dda071f03ca825741d260ce104b5804cc12760e910241844841355013383ca820bc0dda071f096180e24135605bd062d4038e0ade057303bc81fac11ca02f303a1821d41b8605eb00718210412de012503e2830f4069603430035804c6002e07948092c1de40fd608e503a1821d41b860f75006781e540206010b00868372419d20123843482c1401fb030f0015403e6262e0825038f81bb41e76077903f58239405e609f703a1821d41b86097304bd84d3401c6084303048535c207208f7007c81f14240a0c3d001a8220c159500f98412823dc0f5a1317037581bb40e3e071d05e483cec0ef207eb047281d0c10ea07fb03ad82e3c1b860f7503ca803e4021a01830564804140206112706648231401ea106a807cc25ec12e60dc30674835d4160a039701848108c066900e383bc81fac11ca05eb0a7882104021a0b270081839940f2a00df80678374c0f8900bd800984b720173000705758370c034e019900cf806bc0e5606c3039481be40df60739036081cb40e820737039d837441e760f3d00618239413ee074705e5834ec00e2045f07bf845e4150a0c41023884fcc291e051d02b9815ac0ade073d022781ccc0c12090100db821fc017a00b9039a8345c0b2e0731068a813e409e601e1075681cfa0173073907bf81cf410fe0dd103a3806dc1b86072d039b8030c0df6072b036183cec13ee045f08bc8523c0e5e06c1037c81ca41e7a0bcb069d823942336073108e2825840182005d005c801b201830967042f8419c072e0c5d04d5817540bb20ad2805ec1cf4120206c3036081cb40df606f9039481cac0e720f3d05e5834ec0e6e08e500618370c12e600bd065981cd422c2059700368345403c613ea805ec1ce41efe073d043f81cbc0d8606c1039681bec0df20729039583cf417960d3b039b8239401860f3b06e18466c0e6200b5005cc02bc016f1145039f402d612f6045f042f834ec1b860dc906d28017407120c5d020180cd2015f090100af8078c1592009980ac805b403c10071836181b040e5a06fb037c81ca40e560739079e82f2c1a760dd103a381cec13ee073704728030c1e760f2905e0811341e120c550899815cc0ade073f047d8222400a2088504ae82dac164e072e8028c1b0c0d82072d037d81be40e52072b039c83cf417960d3b03a381cdc11ca00c3079d8002c0e660c3d01a580d0c00d6002583978005e021a12068005c1b0c0d82072d037d81be40e52072b039c83cf417960d3b03a381cdc11ca0f3b006783dd40206072f0086833a4187a0b050004c0c24168500078a3d852941cda000904de8001c001601a900d5804cc03421417041781b940e2e06e307b583d4c1a8a105f03eb8005c1062090500128273c07c60329019580c6c062e0aa505e0831d41276093503e0843c401720037068282084264e012305f682f8c17d60be505f4804c400a2015d041a4014610420831038b820bc137a13710972827c4088a08150178823a4166e0a3900a4820ca006f06e3038b83dac0dca0bc10418824141a8a05f502ff830840bfa08350419832fc050e0c5f03d4800bc1b1608208017c048c27750025800580684000e00170418806a4294a082f00048505c0dca0e6d038b83d4c20be07d7037183dac1a8a013300d5826f40eea00bd0473800941a0a0821001783dcc062e002108d6830e40f820835090d8294a005f0007000580684294a000904de8505c105e01ab00d4804cc0dca0e6d038b83d4c0dc60f6b06a28005c106200250682820840eea08e7082f81f5c017a09050a3d82a9417820d4f0993831cc0246050709d18060c026a023304bf8262413e214a7016a8332c102a093b041a805941066105900a4800a605e20b368012c1dd411ce105f03eb802f4137a05f502ff830840bfa083504198096c0049) (ReplayFast.packedGroup 2 0x1109008182cdc04560e710206807f403e6021100f6c2ef4068e038880f3c1b0c0d82072d037d81be40e52072b039c83cf417960d3b03a2807a4120e0737070c822241b8610f703978030c257e073103a0816940c0a0e9300d580796021a023309178040c166e0a1900fe81494141a0dc480d5c1cbc0e620741022681b0c0d82072d037d81be40e52))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc3c80fbc1b0c0d82072d037d81be40e52072b039c83cf417960d3b03a28241c0e6e0e190444843dc0e5e12bf039882f24174e0f3f042881d040bd20e9300d5804340466) (ReplayFast.packedGroup 0 0x40b122d011981ccc19d2))))
def a13 : List (Nat × Nat) := [(3,0x2640f2059), (4,0xfc07603541800b405802b4148095046021407802c), (5,0x7e03b01aa0c906002c0150098046021410006801c00d4040018), (11,0x9483000fa07902080e005a020), (18,0x2520c005602600fa07902080e0040018), (20,0xb803c00f207103601a00a0041), (23,0xbc821809e0490130058010007), (27,0x2020f007083501820b004c823011008603c81a00a804901b80d404c016), (40,0x3f01d80d506483001600a804c023010a08003c81a0040018), (56,0x4041e20d806b83541800a804c02181000790308120040018), (76,0x2c014c070033010006102e014009e04d022008001e00c), (87,0x129070033010006102e013c09a0440180080018008), (90,0x10107883801b00d706002a00f2059), (91,0x3fc1ae0c9057826009c018), (92,0x14107f83e81ec0f006f02f810007e03881a00a0030), (94,0x1500860340118082037014806401c007), (96,0x10107f83b81b00d706a83181600af053027012408a044021c0ac02e), (99,0x7002a0108068030011008203801a8064018005), (111,0x3b01c00bc05802b410a07d030010407a02c), (113,0x10107f83c01c00d806b83401800a804c02181000790308150090018), (124,0x1c00d7064823811008703000d8052027), (126,0x2300d504c025410a038010006402c008), (145,0x2300d5064829013008c04402140700270100064010007), (146,0x1e20e907003541920c0054026011808804282000fa06803000e006a007), (152,0x2520e006002b00fa0790300104070020), (153,0x8083f41d80e006c035c1880b0057829013c09c04601800a802c), (154,0x7f83a81cc0e406c035c1aa0c6053828810e056), (164,0x9483e01c00c9060022010e08003f81e40d006001c00c0040019), (182,0x7f03b81ae0c606002d815e0ad053023811008703f80dc05c006), (208,0x10107e83e01e80dd06002d41500a404c0250070034), (212,0xb260fd07a03601ae0d506202e814409e04e0150084022), (213,0x4a01fe0fd07c03601ae0c906002c015009c04c0238118085034015007003001700b0030007), (242,0x12907f83f41f00f007483001600af05682a011c08c04001c40d0061028013c09a04101c00c0058020), (243,0x8083fc1e00e907003601ae0c906002c01500a004c023811808504001e40c20540278134030007), (246,0x70307603a81cc0bc05802b411808503501980c802c), (251,0x4041fe0fd07803981b00d706483001600a8050026011c08c04282000d4068030815009e04d01c0080030007), (258,0x5c41e00d5064830015a098046022010a08003e81c40d005002681040700300148080030008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbcb069d81cdc11ca006b04e3827dc0e7e0bc905d383cfc10a20e97079d825741b260ce9007183cac187a09150399800e4213e021d00bb8061c020600cf0068809be220a0b8a8131c1b040df606f9039481cac0e720f3d05e581b0c1782073f0444823ec1e52072d069d81cdc11ca00c306e180304138e026302b8809ac021a0183056484424110a0051088b8470204d7057102a98271c0d8206fb037c81ca40e560739079e82f2c0d860bc1079481cb41a76073704728030c1ff60dc9078e801ac0e6a006102cb810941bca097304b7825ac00a200e30969847040e5e04f1035e8538204c709f7036081bec0df20729039581ce41e7a0bcb036182f04111208fb05e482e9c1e7e0851074b81cb41a76073704728030c1b86112900fb8043403c60ac906d48441c04c6072f04418481c1af2053905c54098e2252055304e3823ec0e560d930817814f41e560747039e81644036e0e1f00f080976039205de80fbc154c138e09f7036081bec0df20729039581ce41e7a0bcb036182f041e52072d069d81cdc11ca00c3079d83fec1b920f1d003581cd400c20de504b78038c0e5e102f02a0814f419d20747039e830f4036e0b5303994038e0d8606c1039681bec0df20729039581ce41e7a0bcb069d83cec0e6e0f75001a830f40e6500c1836081bec0df20729039581ce41e7a0bcb036182f040e5a0d3b039b823940186073105a78291c00a6119b008684c840e6a0da901928165c220e03cb005cc0f24075203ec805ac001c15d60dc3005a8038c1cda0743040581fac0e3e06ed0927820fc005a019d00d18384c05e60f3b0417802e408be0c41040c8240c01820843030384a7c0b4a023d0570805be147608248060c1de4107e06eb038e81c7c0eb607fb05c783cfc178e06ed042f8344c0fd6080b07098493c05e6082f079d8117c18820819092181e5410fe0903049581d0c10ea0dc3006082b8408de108b0592820941312044f09508031c0f5a07c500f28043402be023305648040c166e022b00b28101c03fa016f0420805640bd20585026c83eea03cb0e13043a801b400d603650a0082184162a002b0085808c4020a11250115403060ef2083f037581c740e3e075b03fd82e3c1e7e0bc703768217c1a2607eb04058384c249e02f3041783cec08be0c41040c8490c0f2a090303a1821d41b8605a503028030412ee097f04c4827a408da0825095081eb41a2e07db00fb8043404660105008182cdc20a211070206807f403ca0fe880fbc1e540dd6071d038f81d6c0ff60b8f079f82f1c0dda085f0689824ac105e077903a1821d40fd613f90692801b41b4a040502c280d9425860e23062d83174165900c1830281de4107e06eb03768217c1a2607eb04058384c08be0c41040c8490c0f2a087f0481824ac10ea071f02388113c089600c7029281f1414320a15082584a840f5a0d1704b3827040fb603970060803bc12c2010509308262a017300e3038e81c7c1cda075b03fd82e3c1e7e0bc7000381d0c0346082f05758202c0dda0f3b03f580bcc016a0e1303bc821d4005a083f092781bac1b860ab905e081134257612b7062a8210c104a1317095f81eb401720f09087682c9410320461087b802f40f2a07db00998165c084a0183011982b2426960b37082882104029e0e03081a805f20173083f092781fac10160e13017981de4105e0ab9022683154104a12bf03d684c5c10860743043a8370c0b4a0605005c825dc12fe098904f78206421ee079500998043404660105008182cdc045611070206807f4211201e581c48286418c9013384bb81eb40ef20743043a820fc1a32006d067481f6c10d2006106dd810941fd2030f072c84142017308430302816dc107e07eb04058384c0ef2082f055c8113418aa0825095f81eb4262e08750238831e408c20583050682824017a0c59081c81f6c21ee0597021281e5412ba09c101c4804cc081a04f7005c8040a01c700b5000382bac1b8601a700cc8067c035e072b036181bec0e5a0737039d81d141e760e1900618241c03d200e300f28181c0e9205a508a082b840e62073f068b84b440e6901e5839681d140e7200e307bf81cdc1c3200c300f481d040df6072b039d81b0c1e76045f062081cf42486072f043f81ca40d8206f905e482e9c1e7e0851079e82f2c1a76090706e1807dc12ee098904f481cfc25420731068b81cd403ca0b2502278112c216a02490086808cc245e1109059b808ac06c60e7100f98094604220bbc8124c01b400d60365002d800f41bd2037d096782ef203cb06fb039581b0c1e76072d039b8030c0e720f7f036081be40e520f3d05e5834ec1b860e1903a2807a413d2073f095081cc41a2e073504c4825fc12ee124303978117c120e046d02d28181403ca023a811fc28340711023b839781ce41efe085f036181b040e5a06fb037c81ca40e560f3d05e5834ec17920ba7039b8030c0e820e990036836940e66036506fb81614080a0c5d062d8388c0616101080fbc1cb40e8a073907bf81cdc1c3200c300f481bec0e56073b036183cec08be0c41039e8490c0e5e087f042f81b040df20729079e82f2c1a76090706e1811c4150a044b02d2818140a4a0595050c8285418ba023b0086808cc159201f706d4808ac1382008d0398408ee0e720f7f036181b040e5a06fb037c81ca40e560f3d05e5834ec17920ba7039b8030c1d32006b0399800fc0b0a0405071180c2c091e0ab5025e80c84127e05d9027881cd42022119b0102c46640e6101f783a28241c0e6e0e190086808cc15920da90884808ac111e008d00f3c0e5c0e6100e3837d81be40e52072b039c83cf41796072d03a2807a40e6e0e19039d81b0c1e760741036083ca41782044d062a81cfc111200e3030381d240b4a10d509604038e0d8206fb037c81ca40e560739079e82f2c0d860bc1039d83cec0e820f290226831540e7e08890396834ec0e8a01e9048381cdc01860e1906e18038c130e097704bf8262413de073d087b81cbc03ce0b25022e81184202e01f703a3808141471) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21d839b81cb4018607490a6b81cc4138e12d9039a81cfc038e0889047d81b0c0d8206fb037c81ca40e560739079e82f2c1a7608e506e4801ac1aea005f013e8038c0e5e0ce9010e815c40426005101c4805dc081a01870081409f6138e01c7047d8221412de0b6b073b836a422f611cd01cb408760d8606c1039681bec0df20729039581ce41e7a) (ReplayFast.packedGroup 0 0x1bf80a682424162e0c1106068481c037d))))
def a14 : List (Nat × Nat) := [(90,0x8083801b00d706002a00f2059), (92,0x7c03d81800be05c82dc1500a604c0258070036), (96,0x3fc1f00e606b830015c0a804c02180f2068030811803000e), (113,0x1aa0c906002a013008c04282000d00380168094040018), (153,0x9403fc1e00e006a83441880ad054026010a08003401800a003801800b8040007), (183,0x2e00f0070033810007f03881a00c0030), (223,0x5001aa0c004601e40c205d02a012c08203a01c008003c01c0090034014004), (242,0x4a01fe0f006483181800b005782a013008e04382000e2068028013c0820380148080032005), (243,0x7702f81600a604c023805c018), (251,0x4a01fe0f107683a41aa0c906002bc15009804302000f20700340184040018), (258,0x7702f81760ad04c023805c018), (270,0x25010007f03c41d20e6072035419c0c906002a013008504001e40d00610230080030007), (285,0x2500fd07c03601ae0c606203001600af054026011808804381e40d005401b80c0058018), (287,0x7603a41ca0bc05802b411802c), (292,0xe0612807f83a01c80d706302c015e0ad054023810e06a03400e006e03001700a4010005), (296,0x70307503981c807103781a80c804f), (302,0x10007f83d81dc0be03f01840be04f), (305,0x2000ff07c03c41d20e607203801ae0d506703241800a804c0218100079034018408c018), (309,0x12808003fc1e20e907303901ae0d5064830015e0a804c021810007903881a0040018), (311,0x3b583c41780ad05202300f802c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fb039581cec0d860f3b00df8117c1882073d048081ce41efe06c1039681be40e520f3d05e5834ec0e6e08e500618370c00ae0745092181cbc0476074908a081cc41a2e0967039a84b442552073f0086808f413d2006d01158463c06ca0565027a8464a0477072d03a281d040df6072b039d81b0c1e76045f062081cf40e720f7f039b82394018612430397821fc12020729036081be417920ba7079f821441e7a0bcb069d808ec15c2046f084582c940e7e098902278112c1f5210b503988345c0e6a12d10124804340466122f088482cdc20a20363067280a5e14da0f88811dc1cb40e8a0741037d81cac0e7606c3079d8117c1882073d039c83dfc0e6e08e500618490c0e5e087f048081b040df20729079e82f2c1a76003d0086808cc15920da9008184424166e022b08288223c19ca01fd0163802341f1205ab02d6810340e6209c107f4828641e56044b0077c28341eaa0388801ec1b0c0d82072d037d81be40e52072b039c83cf417960d3b039b823940186073b0036800f40e7e096908a280a4c0e61003d839c83dfc0d8606c1039681bec0df20729039583cf417960d3b039b823940186006b0432800f400da074503a081cec1e76045f062081cf42486072f043f8240417920ba7079f821441f5210b503988345c12ce03650a00827040e6a0de908a580c8c00b6037d084f8095c01de0bbd0225814641eaa023b013a80a56048e07468077c095c0a220a15013a80e5c124a110900778045401650057839c806fc1efe0741037d81cac0e7606c3079d8117c1882073d043f824040e5a073704728030c1b8609f705428015c0e92016d008682d7c2552022383988345c0e69016d83a481ce41efe045f042f81b0c0d82072d037d81be40e52072b079e82f2c1a76073704728030c1e760dc90035800c40e5e09cd011181cfc12d2029303988345c06ca055700b681cd205270e3706e34088e0e92045f042f81bec0e5606c3079d81cdc038e028703988345c12ce0365039a8317401da025b067a8088c1cad028785b682d7a00af073b03a081bec0e5606c3079d806fc08be09f702388112c089e0a85095981ce41efe0c41039e821fc120206c1039681be40e520f3d05e5834ec0e6e08e500618370c00ae0ac9044780a1c05131389039f40a1e0e6e010d06d48441c0e720f7f037d81cac0e7606c3079d8117c1882073d043f824041b860ac904fb811c4089e0729036081be417920ba7079f821441d2e088d005781cc4036e0d1705c581cd420fe12a90a434015e0e720f7f039e821fc120206c3036081cb40df606f9039481cac1e7a0bcb069d81cdc11ca00c306e1837241d32006b0399800f40062072f0143838dc00ae02830859832ca050f09cd04fb81ce41efe073d043f8240408be085f039581ca40d8206c3037d81be417920ba7079f821440e6e08e5079d81d040e620d1704b38154c06ca073501cd831741fd2005b014380df422120bbd00b1808f42025028784e68370c1b2a0d9304c583cac066a09ad04d780a16090a0e068141c1ce41efe072d039b823941d320733036181b040df606f9039481cac1e7a0bcb069d8030c1c6e088d002b81cd416d6032102cb836a416d21107013ec0ea4079101bf837d81cac0e7606c3079d81d040e5a0f2900df8420c03d20f0900fcc27dc0e8901bf839d81bec0e5606c3079d81d041e52044d062a81cfc11f606f9039481ce41e7a0bcb039681cdc11ca00c303608370c037e074500d581d24199601c70943406ae0d8206fb037c81ca40e560739079e82f2c0d860bc103a281cec1e76074107948113418aa073f039681cdc11ca00c3047d84afc11120d3b00fc825dc12fe098904f781cf421ee072f00d582c9408ba046109608405c04fa010d011984424166e10510672807cc1f120f4902c180d1c1aa5027d839881d14089a072b039481ce40d8206c3037d81be417920ba7079f821441d2e072d079e82f2c1a760737047283cec1ff6006d0035833a40e6a005f061e810940e660e710916800e417160f6905de406ae0d8606c1039681bec0df20729039581ce41e7a0bcb069d81cfc11f60737047282f0411120745039e843dc018612bf039883ca40e8201ab0086808cc245e0103088482cdc20a20a3b050c809f41fc20ce480d5c1b0c0d82072d037d81be40e52072b039c83cf417960d3b039f823ec0e6e08e505e0822240e8a10f703978030c257e0731079482f24174e0f3f042883cec0e820ffb0036801ac19d2073504358017c00c20c3d02cb810942582101707f481ccc25720e7102af800e403560263828c82ef203f306c1037d81be40e52072b039c83cf4179606c305e081d140e760f3b03a083ca4089a0c55039f81cb40e6e08e50061823ec257e07310444834ec1e120471022e81184258202630086808cc15920103088482cdc20a20885003f83e240e5e09c1013e83d240e8e01f90028409f60e5e0a0d050480e24081a00508131c118408ba06c1037d81be40e52072b039c83cf4179606c305e081d140e7e072d039b82394018612bf0398822240e820f290226834ec1ff6006d039a801840b2e0425095c806ac0b52051902d080f2c260a0f47018f8129c135601e381848126203570741039681cdc018606fb039581b0c1e5206c1037c81ca40e720f3d05e582f040e8a08e5095f81cc41a76006b00f181494141a0a0900d54078e12fa09c1007181cba035706c1037d81be40e52072b039c83cf4179606c305e081d140e5a073704728030c257e073107fd81cd4084a0d3b003680184111201ab0442825bc17ee113c80d5c1b0c0d82072d037d81be40e52072b039c83cf417960d3b039b823940186006b039881d041e52044d042e82f041e7600e3017a8014406120fe300d5406fe0d8206fb037c81ca40e560739079e82f2c0d860bc1039d83cec0e820f290226831540e7e0889047d821740e5a0d3b039b8239401860dc304fb84acc27ca0d510784811c408c2026303a480874021a018300f182b241b52010306648387c110a00f5007382314037d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5530212825ac23c601f903ca833a406f6037d00df830f405ea0f2b02b881f1406121315091b826aa03f3077903f583dd418c501bf83bc83c740f5a055303f581d0c10ea14f104b7827dc11ca102f067482104187a012503e24015e016a000705758069c033e01af039581b0c0df6072d03a081cec1e7601bf022f8015c03d201f908bc4015e0e82) (ReplayFast.packedGroup 0 0x1bf879d81de40fd608e503a1821d41b860dc90a7883c7400d6006104ba825bc0f5a))))
def a15 : List (Nat × Nat) := [(30,0x2500ff07803a41b00d706002a013008704001e40d006102a0120040018), (43,0x7003601ae0c005401e40c2059), (119,0x7603a41ca0d806b83241880bc05802b4144092045022009002c), (182,0x2500fe07883a41ae0c906002a013008704001e40d0061028008003000c), (213,0x10007f83c01b00d706002a013008604001e40d006102a0120040018), (223,0x2500ff07883a41cc0e407003601aa0c9062030016e0a8051026012408a04282000d006002a00e000e004), (241,0x7a03601aa0d2062027410a054), (252,0x7003541920c0054023011008504001a00c00380168094040008), (273,0x6b832413008804380d805c018), (285,0x10007f83c01b00d706002a013008704001e40d006102a0120040018), (305,0x70307c83a81d20e606481a80cc064), (318,0x7b02f81720b705a829812c036), (321,0x12807f835c1800a804c021c0f2068030814009e02f013808003000c), (322,0x7983701b00d706a82d4128054), (323,0x6002000fe05002781040700300178080018008), (324,0x7f83c41ae0c904c023809c018), (329,0x12806b832415008e04381e40d002f014809c030008), (330,0x1f809803c81d40e6018), (331,0x2000ff07e83b81cc0e406b82f810e07e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f800382bac1b8600b5002b839b40e86080b03f581c7c0dda0b8f03ad81c740dd607fb03bc800b4033a01a3043a823941e760f3f041782f1c00ee085f04958117c1a261477062082064007e083f05348240c00f20843094f845040216010d03d6803be00da006b0a008023610c20081858a800aa00f30779041f81c7c101606ed079d8117c18820819037581c740eb607fb05c783cfc178e085f068981fac11ca0a69092181e541206087f03a1821d41b8600790086808cc15920105008180204166e022b082880594111e110700fe8023410820f8903d68103413820fe901b1829b4089600ef0592401e60ef2083f04058117c18820819037581bb410be0d1303f58239414d2124303ca8240c0e8608750035821840212097704478422c08e2044b003c404260ef20743043a81fac11ca006d041f8117c1b8600f9068581eb4138201e5003fc451410490079841f8240c0fd60a69037581bb410be0d13043f824ac0ef208e503a1821d410160dc305b582fc417ee008100158414402ca0323082584a8c1081003f837581c740e3e075b03fd82e3c1e7e0bc703768217c1a26080b079d8117c18820819043f824ac28ee077903f5823940e86087506e1827dc2566047105428113c0896051d006381f14007e02f1017580bbc108608410a73841fc0b0a08f7002e81e5400620ccd003582f4c1592000504468388c0f5a040b0894808241e21005d820284722007f051d022581bac0e3a071f03ad81fec171e0f3f05e381bb410be0d13040c821fc08be0f3b03bc81fac11ca0743043a8370c007e010d00a480414108611070a73823dc1592088f044681eb4138e055301cc83e24072e0a29009a400fe0e8607eb049581bac0e3a071f03ad81fec171e0f3f05e381bb410be0d13040c821fc089e00c7028e83cec0ef208e5043a8370c1b92006b0430800c4007e0795003c8210c0102010b003f800ac111e0323007c801742271008183f584aa416be1174803fc1bac0e3a071f03ad81fec171e0f3f05e381bb410be0d13040c821fc08be092b079d81de40fd608e503a1821d41b86010b05b5800ac23020323055385004254a107a803cc1f1408be077903f5823940e86087506e18539c11ee007904478223401f207ad002e8500424d60b15072f401e617e20b6b00158040c06460407055a8123c091a0e22803bc015c000e074300d1820bc0e3e0e6d05758202c0dda0f3b055c801dc2106124f04fb83c2200ef0057055c8001c15d6080b038f839b40dda0f3b03a18068c105e044d062a84c5c104a06eb038e81d6c0ff60b8f079f82f1c1782077903f58239410ea002d005a8370c0102083f053484adc25760843095f81eb400ee010d00c1808cc15920105008182cdc20a208850883801fc1f12079504e0801e4130e097704f783fa42332081909a5807f4108205af020683a4c071209ab049d80d1c09ee0e910843812ac1bf50079841f8202c1572044d062a820940ef207eb047284afc0f5a0103003f81e541382084300828441c110a1317023881184017a07db02cb8177c206a017d00a7820640a8e103907fe8210409aa14e909a4401de0dd6071d038f81d6c0ff60b8f079f82f1c0dda0bc1041f8202c1e760ab9022683154104a077903f582394257e07ad042184c5c0e86087506e18346400da006b03ed821a410d60597021284ae400f20103008481e5402660f0902388117400ed0109841f81de40fd608e5087b807e412be0818803bc113410ba071f037683cec0fd608e504ae833a400ee09c1061e80bd40f8a0309006884d2407120a0907a4401e6107e08e503a1821d40216023d05b5800ac166e08850187801e4270a0b048040c015c1572000705758202c0e3e0e6d037683cec0e8601a304178113418aa1317041281bac0e3a075b03fd82e3c1e7e0bc705e081de40fd608e50016802d41b8609f70959835441e1204710230802f40fb60081017580bbc1086084102cb83e64024a07ad01248291c2706010d01128042422460fed08628128409ae0a4f03e240496084a14868040c001c15d60057040581c7c1cda06ed079d81d0c0346082f055c8113413ee0471023083c2425660c55098b820940dd6071d03ad81fec171e0f3f05e382f041792077903f58239410ea002d005a8370c010208430a6b81eb4024a010d00828040c01ea00e7014d81e541eea1207006981f1410820f57018683a440396048507af840e41106142c814dc271c13ee13170412811340dd606ed038f81c7417920e6d079d81fec0eb60b8f04ae80a6c25761181047b8364c0a7a0d49081c811e410820f4b006cc03641ead029b80c1820940dd606ed038f81c74179207fb03ad82e3c15920cc9046283d5c027a0147040c806fe0a7a0ef28092c4c5c104a06eb037681c7c0e3a0bc9079d81de40fd608e503a1821d40ff6075b05c78370c1b92006b0434804940f2a01f904428257c1032118105f882d8c16d6002b066480414020608c3009e803d401ce0f568092c1de40e86087503f5823941b92086900358113410ba0dc304ae833a403f20c3d017a81f14061e01250015821040216110502068040a01030057000381d0c0fd60779037581c740e3e0e6d03ad81fec171e0f3f05e381bb417820ab905758202c1e7601a304178113418aa131704fb811c408c200bd03ed83c241aa213e509598239410ea002d005a8370c0b2e01bf00868041402060249004084aec23021129029c814f410820b2703ca402060fd6110700c180434262e0825038f81bb41e760ac9014d815c4053e008108e081e5401bf1207042040206138e0081096d8210401b600de814fc084c05920176814ec11341ffa0d4909e640a6e110a055304fb81fac2252029b03ca8481c1106102d042040a6e13ee102f04208033c0f8a029981a1830f2049307eb088381d0c0ef206eb038e81c7c0eb607fb05c783cfc178e06ed05e0802f40fb608e503d682d3c00a61321000a802e416d101bf841782ae4089a085d037581c740e3e075b03fd82e3c1e7e0bc70376806fc1781) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd1006682e2c200e0aad01c782eac1e920533039e82ec41f1a0f2b07dc83b84109e0b290242816441ad60b7f05cc827841f2500798399825740e6e0e1903a281cac0e520739036081b0c0df606f905e482e9c1e7e0851059b808ac15fe0fb5010881cc400f20747065c84d1a00f3095d060d8015c203601f3051b801de06fa0bbc802bc3f3c1af1) (ReplayFast.packedGroup 1 0xf306c3037d81be417920ba7079f821441d2e0d4304ae80ce413920ced061e80c240e660079011e8090c1b52010305ab823ac019e))))
def a16 : List (Nat × Nat) := [(31,0x3801b00d706002a00f2059), (43,0x164c1fa0ec06a834010a04c), (46,0x4001fe0fd07d03c41920b505682880f8070), (59,0x703073039015e0ad05581a80cc064), (60,0x3fc1e00e6072035c1aa0d006703241800ad054828813008504001e40d0061028013c08c04202080e0060022010006001c00a), (63,0x3fc1c00d706482bc0c004e), (64,0x11804c025c10e0380100064028008), (70,0x23009804b821c0700250100064010005), (108,0x1bb8afa0a203e816808404101e80e804401e), (111,0x2800fc07003000f206002080e005a020), (119,0x9404601920c605782a013008703400e00600290100064010005), (146,0x7f83f41f40f106b82dc15e07e), (223,0x7883541a00cd06502b411804c), (332,0x3541920b50568230110085), (334,0x7603541a00cd06482e813c092046022810a04c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72b039481ce40d8206c3037d81be417920ba7079f821441d2e0dc3003b825dc12fe098904f4802cc0e7e11bb039880d441bd2009503978406c230e0733011e8040c22121207006b80e5c1716055f05128161414da0f2b055b8175c1c09009583a281cdc1c3200b308dd81cc406a20de9022f8217c1a860c5d048381cf40d8206c3037d81be417920ba7042681ce40e52072b06e180254236e037d06d484424214600e5007583fa404560bad02af80914039101b3828d8055e08960b24808ac06cc03c100b3839a80d5419650095839e81d1408be072b039481ce40d8206c3037d81be417920ba7079f82144022a023d059b808ac15fe105107da8461c03fa0ce500f98428c0422073105a6830d4213e0c45039a81ccc04ae00950191802ca00ef073b06a18117c1d460745048381d041882073d039b838640e560729039c81b040d8606fb037c82f24174e0f3f042883a5c1b8610b902388394c089e007703978406c230e11370399808f4162e01b7008182e2c01ae0585054d82acc14420a2302e78181c0292110900ab846ec0e62035104e18075e12ce0de880abc1cd406aa032102cb804d607aa03ca803bc1cec1a86045f075181d14120e0737070c8217c1b8609c9003b81d2422820731068b80d4412ce0735062e84b4425520cf5039f808f42321007784e481cec0e820d43022f811c4089e0e530542842ec2172073907bf831040e7a087f075181d14120e0737070c8217c0d8206c3037d81be417920ba7042681ca40e560dc300a4842d400ee023d0120809141b5201030884823ac02ae01350438848e417ee0fa9062e8223c11160731073882eb4236e01c9879582ec40b22084f06fa82dfc09e204f905d2807841e7201b306784055e0e720f7f039e821fc0e8a0907039581ca40d8206c3037d81be417920ba7079f821441d2e073703a08370c203601fb089b81ccc02ae0b1700db8101c02820b8b02c283d2415360b29029983cac090a059107b782ad41ad6030b018e80e842021014983a28241c0e6e0e1906a181cfc1bb6114507ae81cd40e620ff5011e84842026b09c9039c83dfc0e7a087f03a28241c0e6e0e19022f8217c1a860741037d81b0c0e560dc3085a804d400ee023d01228040c22120149039a846ec0e62035104b380e7406f6037d01bb831741e5603f10242816440afe0df50278813e4135601e10185805e6162e049a80a4c27240e6e0e1903a28117c0e560729039c81b040d8606fb037c82f24174e0f3f042883a5c1a8603550190831841afe0ab504b781ccc090a122d006883cac151a0b8a803bc27240e8a0fb5003b804fe06a20730809ac27240e8a0907039b838640e560729039c81b040d8606fb037c82f24174e0f3f042883a5c1a86036f01b680cdc0e66122d05c583d2400ee023d0884804cc23760731068b8259c073a037b01be83d8c1ef90133839a8042606421148803bc1d1420a20fb5003b834b40e610083801f8069c1a860007057581cec0e6e019f03a081bec0d86072b00d78370c1e52044d06df81d141c3200830138809cc23ea01e90784843b412fe0989039e803fc06820339019e81cbc21ce0732807fc30f42141008380038069c0d8206fb037c81ca40e560739079e82f2c0d860bc1057581cec007e0d4300cf81d041e52044d062a81cfc111208fb039b836fc1c320745042e806bc03320dc3008481d2400f200c30062802ec017e0735039983bf4067a030d039e830f423e60dbb06768221412fa0731023881cbc06ee0fb507d48086408c201fb01ab80904048602350560805dc01fe01d70041833cc1232011f864e8047c1da10109839f8222411f60745039d84b04038e0a3b01098118410ce0243012282fdc18820179070f802d6029a073c803cc1b040df606f9039481cac0e720f3d05e581b0c1782073b06a181d041e52044d062a81cfc111208fb039b836fc1c32074505e482e9c1e7e0851074b802d425820079008483c2421da0b25069d825fc1312073d022e843dc202e072f019c833b4187a03090399848b417160a37091983d2400ee023d00818442401a21007029983e341e560fb90594812140b220d6b024f827840b820ff904d5402d60d8206fb037c81ca40e560739079e82f2c0d860bc1039d8350c0e820f290226831540e7e0889047d81cdc1b7e0e1903a28118410ce0c41023882c940e7a051b0289843dc0e5e00b5048982bfc041a013f07958090c02f2059100e4837d2021306c1037d81be40e52072b039c83cf4179606c305e081cec1a86074107948113418aa073f0444823ec0e6e0dbf070c81d14258200790784843b4164a097f04c481cf408ba0109039b838640e8a044d039581ca40e7206c1036181bec0df20bc905d383cfc10a20e9706a180ce4187a037101ba841c40e6610a1080d848b40b4e0b8b051b848cc072a039307f0401e60d8206fb037c81ca40e560739079e82f2c0d860bc1039d8350c0e820f290226831540e7e0889047d81cdc1b7e0e1903a2801e412fe09ef039e8405c016a010983978406c0e6600cd819e830f2016b09ef039e811ac1312097f02898146c0e6e0e1903a281cac0e520739036081b0c0df606f905e482e9c1e7e0851074b8350c0e8203390676830f406120733080d848b417160f49051b801dc047a010300688401c0a660f2b07dc848d4090a059106fa835ac09ee09e10808401de0e8a072b039481ce40d8206c3037d81be417920ba7079f82144166e022b07da807cc042200770398401e60e760513028d81b040df606f9039481cac0e720f3d05e581b0c17820d4303a083ca4089a0c55039f822241b7e0745039b83864258208fb05e482e9c1e7e0851074b811c400f2072f005a8406c230e0733011e80cf4061a010308848481c01ae0b8b02c283a4419fa0485087a81cd41e56121102ae81cc2016b0745039581ca40e7206c1036181bec0df20bc905d383cfc10a20e97039b835e41dfa073305ab808f4166e0cb900ff8015c1715007982898146c0e7e08fb039b838640e560729039c81b0400f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9503a481cdc0e760d43022f83a8c1c32074506e1801dc12ee09e9005984b440e7d0095839d8117c1a86073703a081bec0d860095006180314017600bf039a802cc0e66035501908165c12e6097704ba825bc12ca037708d982ad414a20a6b02388123c091209ab01d583262012b0741039d8117c03660d43075181d14120e0c41039e81cdc1c32) (ReplayFast.packedGroup 0 0x3bc0664012a0749003b8099401760735068b8376c0e62073f00e38397200ef))))
def a17 : List (Nat × Nat) := [(59,0x1e00e006c035c1920c0054826011008704001e40e206803081640a80500240104060018), (60,0xff06c035c1800a904c021810007903401840ac05402400e0040018), (65,0x7003601ae0c004301e40c2059), (89,0x6b8324152098047021c06c018), (90,0x19809802e812c03000d), (102,0x3541920b50548230110085), (127,0x1f00e806a83241800b0054829013008c0440214070028), (132,0x7f835c17c0b805b829810e036), (138,0x16007002000c205e02d814009a020), (143,0x1aa0b505482140c805402401140840340140094044004), (153,0xff06b82f81700a604c021c06c018), (154,0x7b02f816e0b5054829812c036), (159,0x1520a704c021c05c018), (164,0x3fc1e00d706803241800a904c021c100079034018409c018), (171,0x3a01ca0d806a832418c048), (188,0x7a03601aa0d204a01840ba054), (217,0x3941b00d50648318152048), (235,0x3fc1600af055029810e02e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf2a8038c1cdc0e5a08e500618466c0e6a0321003881cfc12d211fb06ea8165c234607488038c1cdc0e5a08e5006182234050e0ac903a480a0c1b910003839b81cb411ca00c3037d81be40e520739079e82f2c0d8206c305e482e9c0e7609f5079d81d041e520bc1022682c3c18aa0471084181cfc08ba046104448000c0e8a12c103a4806ac0a0605a502f6814940e8e0a0b0504833bc092e0733018782c24245a0b0d06bc4000e0d8206fb037c81ca40e720f3d05e581b0c1782073b079d81d041e52044d062a81cfc111209f502388118408ba0b0f084181cb41a7607370472801c427ca0d5100018271c02b2057100e6809ac02e60ac9044280142039b073f04448420c0e92021d00e4c084c16910173884181cdc0e5a00c3035d809ac2382017180868442202b309c7036081bec0df20729039c83cf4179606c305e081cfc11121083079481cb41a76073704728030c13ea0741007281cbc1eea073300a881cf411060e77056481564043a01f702be405460e82030d02268131c12be0d83067783cac0b0a052d002840396138e0741022681cdc0e5a08e504fa81bec0d860f3b04ae8364c1e56048500608014400ee02990399403060992008387dc8127a00ef0737029d8150416a607468001c1cdc0e5a00c303988030429ae07488000c001c1b860aeb001f801dc1cda0743040581fac0e3e06ed05c781d6c0e3a06eb03fd800b4033a01a304a883cfc105e0bc7069c8020c10be045f068983a8c18820e19041f829a410320903043f8000404e611f500f48444c231a0ae1022782624104a0005000181e541eca07c501a680dcc228e0ee701ad8022e0f5a11710043c03a40fb50003819b8000a000b098904a88377406ea07db01a880d6c0f5a00e908b84000e1256074306e181f1421420003019d82fe41d06088d019180012000306eb038e81c7c0eb607fb05c783cfc178e06ed042f8344c105e080b04a88117c18820819043f83a8c107e090303f5829a41c320743069c82f241b86000103ca843dc230e01fb011e808c40482023500828040c119208eb006983d5c29da08630432800ac010e03230045800161ece07ac8000c1bac0e3a071f03ad81fec171e0f3f05e381bb410be0d1304178202c12a2045f06208206410fe0ea3041f8240c0fd60a69070c81d0c1a720bc906e180544130e097704bf827a4104a0fa903d68345c06a20c4503ed83174162a126708db805c40f8a0173011e808c404820bf700828040c0056088b00728101c000a0863000083d5c1182013d04d58056409b60c9880b9c2724107e0903053482cdc230e016500fe830d410810171837681bac0e86071d038f81d6c0ff60b8f079f82f1c1a72083f04818217c1a26087f06e181fac1c32082507d481eb40006002b0085808c417e201050115805cc02e2125c80a8c20bc10160951022f8310410320ea3041f8240c0fd60a69070c806cc08e210bb022780544104a096906ed81f6c0392031d09338412c22fa0a7707fa40726107e045f0495825440fd60f67089d845040f59015184e481bac0e3a071f03ad81fec171e0f3f05e381bb410be0d13040c821fc107e090303f5829a41c32045f0417825441f5207ad068b80d4412ce0c5d0933837a4236e037d0795812141c0a04f104d582584131609af04d683dbc0936084102bf8510201070077037681bac000e0743038e81c7c1cda075b03fd82e3c1e7e0bc7069c8068c105e003f05758202c12a2019d001681fac1b860ab90226831541b7e0825098b820fc14d208fd0041809cc23ea01e90784843b412fe0989040c803fc0672033d03ca840040f890083840582544105e0ab90226836fc107e0c550412823f40fd60a69070c84c5c0dd6071d038f81d6c0ff60b8f079f82f1c0dda0bc103a1834e41b8600830620806cc08e20b25040c825dc12fe09890289843dc0f2a03390676830f4061e07c509168210402a2023d01188040c00561057000a8004c0a6607db00e3c3cac036f059300bec1214096d0151841f823f40fd60a69070c81d0c1b860b3701158332c1f6a01fd010d8210c0f5a105705a68040c0fb600958085831ea0107080b04a8820bc1572044d06df820fc18aa0825047e81fac14d20e19098b81bac0e3a071f03ad81fec171e0f3f05e381bb417820743069c82f241b86045d023080254130e097704bf8262413de046b040c843dc0f2a03390676830f4061e030903e28020c245a07ad042084b0c2466121901be83cac1f720485091b8127c135608bd00a8808f40462024305fb804140206002b0440810b411d6001507ab80ccc027a01cd00be405460f2a083f047e829a4166e022b0665807f416020843080383d240b2204f70215817140bcd0095840582544105e044d06df820fc18aa0825047e81fac14d20e19098b81bb42172015103ca843dc10320efd03e282d5c047a0b37065c807fc01290151823081174107e0825047e81fac14d20e19098b820bc089a06eb037681c7c0e3a0bc904a881fec0eb60b8f04ae80ce413920ced061e80c240f8a008303d680544103210f70916821042586121901be83e341e5601b7091b8210c13560a3b0946822f4047a0bf700e58449c11020f5680dbc12141652059104d5825ac09ee0deb0670405460f8a083f03f583864038e0103011e82dac166e015100db4071e20ae00cf02a282102036f07c504ae853ac0a8e0095881c82102010708fd070c84af200ef003f000382bac1b8601a700cf806bc0e5606c3037d81ce40e820737039d8350c0106045f07bf83a8c18820745039e801dc04e2027308fa807a4231a0ae10845825fc1312073f0059802540e5e01fb07b281ccc01ae073101a88451c01d7034d01ba4035e120e0e19085384842012b0d43037d81b0c0e560095068b80d44228e0375019b80fc2012b00b303a28241c0e7a0737070c8350c0e6212110074822340432023d07ff808b406b601fd00fd8339418c20373061a80fc200ef01a7000382bac0e76003f06a18020c08be0ea303a28241c0e6e0e1900d78067c00ed) (ReplayFast.packedGroup 2 0x729079e82f2c1a76073704728030c2566007103988345c12ce073500b6813941c0a0f2b00ac805cc0e5e00310679806ae02be006a80b9c154c138e08e5073880df42212039b008681acc1b9101598272838140be209c70396827d40e6e0159039784434291e074680b6c1cdc0e5a08e5006181d2425ae016c80acc271c13ea04e502f8838141b26))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x737039682394018612a108a08466c0e7e0749039a8138c1eed0031839c83dfc0df6073b036183cec08be0c41039e821fc13ea047102258113c0e5a1179054281b040df2) (ReplayFast.packedGroup 0 0x1ec08ec007a05ed00af8339402a5007183a281ce41efe))))
def a18 : List (Nat × Nat) := [(0,0x1c00d806b83000f2059), (1,0x1c20d806b83001500a204c021810007903081780b80540280120040018), (2,0x7403801a20c9054829010e07103001400820300140080010005), (24,0x3c41c20d806b83541800a8051026010e08003c81840b80560280120040018), (30,0xff07803a41c20d806b83301800a804c021c10007903881a00c205c02a014009a048022008003000c), (56,0x3c01c20d806b83241800a804c021c10007903401840ac0500178080030008), (59,0x7883b41800ad04c02000f205c01a80c0040018), (65,0x1fa0ea07303701b00d50690310144054), (67,0x1c00b6030010407e02f), (69,0x1c00d106482d815c07103001400820300130080010005), (74,0x14104c00e006e02000c8050010007), (96,0x1fa0ea07303841b00d50690310144054), (107,0x3c018008003c81c40d8061027810406e02f), (114,0x4001e20e607203841b00d7064830015e0ad054028813008504001e40e006802e0150040018), (117,0x7402e416a0b00548298110028), (168,0x7883981c80e106c03341920c005a82c01500a204c02141000790340150040018), (184,0x12907f830017e0800388184082038), (190,0x7b03cc1b00d706a831812c056), (213,0xa682a00d003801800a4048008), (219,0x7983601ae0d506302dc12c056), (227,0x3a81cc0e406c035c1aa0c605b828812c056), (228,0x12906701fc0e205e028013c08c00e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50101a48199c1e8a0ce103128198c12d60e0d09d9844640836063304ed8275c0ca211e3031f80d840c5214d102428164c0cda069303064076e12ba093b00ecc0c24267901cd847b8033c16a6010300ddc061c03730b6b00d8c053c199101af81268033c0ee6132504ae827e411b60b5f0110850fc16a60187015781504054a02bd00bb823dc035b0b0d03b84069e0ee609cd04fc82b8c0be210cb04b9826e4137604c30263826ac0ee200c303b2806360aa611ae8061c23dc019e08db05a98040c2812018705b580894220500198001800041cde0007036181ca40df206fb039c81b040e6e073b05e482e9c1e7e0851074b8006405d602ef030181d24171604c908654006600020e6f000381ca40e7206c1036181bec0df20bc905d383cfc10a2073b079d827e414ca044d02388118418aa073f06a881cb4226612b3058784f942032086d039b8239401860003000c82294152e0ae303a381d24034e072f00d7806b4031a04cd09cb80c3c061a13670399406be000e072d04368097c049a024b012381ccc061a138d024282efc1776005f010f82ffc00d901ad839b81d1c01aa073f036081b0c0df606f905e482e9c0e5a086d04728030c266a0dc9003582d1c2682003503998080c061a0b0306bc4069e000e0003000082b8c0e920a9703a3839bc0e520739036081b0c0df606f905e482e9c1e7e0851039f827e4089a072d079d844cc10da073700618273402b20cbb03998033c049a019f039880314099a0aaf02b780694031a139680d2c2574061e093b018484d9c267900c581268033c10da08e5006184d84266a0dc90062815042681019f84728442c148d0199833c813a40cf50197847b815e407120e65006d8061c055e019585b583324029e02a08072c1d1c0a3a073f039b81cb4018600e5099a8033c01b60dd3039940646037601b906bc8063e0a7a0ffc80a4c1cdc0e5a00c302728432c0b2204dd04fd82ba427ae12d9021281cd201d3010d013c8060c020a0c43013a403960a3a095d04368239401860dc90035833a400be038905de8036c122e13408062c147412ba09c704368239401860dc906748017c071a038901be8036c1e561341048a810a200e307370396823940d8606fb080c8291c29ae0053008681d24264201050272817c401d200f3039a8165c064a05e302ef8014609720a3107a640066000e0001073781b0c0df61019022d81cfc11120461039481ce40d8206f905e482e9c1e7e0851074b83cec25660a6509f281cb410da07370061827e40006044d05878354400e2056d02b8815dc0aea08fd000c81cc4007a0749096c81cd400a2072f007280644031e018d00ca401460e6206c1036181bec0df20bc905d381ce40e5209f904ae80144148a0e55066c825cc137212b5080840066000e073703968030c00020e6f036181bec20320003000c8064402910071800381bec00020e6f036183cec14ca044d06a8827e4161e1019022d81cfc11120729039c81b040df20bc905d383cfc10a20e97095984f940e5a086d039b8030c000600c500cb80644031e018d00a4801c40e5e0195044c823dc1af2095f0586847a401c6053f093681d1a032b06c1036181bec0df20bc905d381cdc0e5a08e504fc805cc00d600e304bd8257c152e073d00c9c4cb40e8d0173808682b24164e088305c5835e402db0539002b401c60e6e06c3037d840640e5a00c30398800f40e9212d9039a8271c10da08e5079d8299413f2095d00388364c1e56048502c9805b409ce04df065d81ccc1eea007704ae8271c0d8206c3037d81be417920ba7039c81ca400a20e5507dc8396c2022136f01c5405b614ca073104e3801c40d8606fb080c8116c0e7e0889023081b040df20bc905d381cdc0e5a08e5006181ce40e5209f9058d8141c097204c902618132c12e609b90192801442022120100afc15a420cd015984ae827e41af20151829e82c3202930737039682394018606fb0361827e4148e14d70086809e40e920105013a82b8c09ca05f100798166401cf09b902f184c141b4d00c5800381bec00020e6f036183cec14ca044d06a8827e4161e1019022d81cfc11120461095984f940e5a086d039b8030c0006001903988271c007a0749096c803140e5e0f750399805440e7a08f70072c001c00020e6f037d81b0c1e7612b309f281cdc0e5a00c307ba81ccc02a2073d0186811341aa20461022d8000c01ca01ad00ca812a409320c230787809d2018b073504e3811340d8206c3037d81be417920ba7039b81cb4018607390394827e412ba00c50266801c4155e0b1b06c9826e4137604df025781284095a0f2b08088293c0746041b01f680f3a01cb073f039b81cb411ca00c3036081be41eea073300a881cf411060b6b05b18041402060cc900738034c01ea013d060540316138e095d0072801c60ade05f90028400f613f20ae30272817c40aa6097304dc8369c083a141b09828018427ae059701b4400660e6e072d047281be4148e0053008684c84020a01930463803a4035a073500d880c94003100038000839bc000e01a700cc8067c034a01af00ef8076403b601dd036181bec0e820737039d83cec13ea0003085c800f410be045f085d83a8c18820471054281d141c32073d022781484226e072f04e4801e400e20731068b80d4412ce0735062e802ec0e92119300768096c017f0217053d402ee09ca0de907028498a00f300c30062802ec017e073506c381cca00e30737070c81d1413ea114103a4813940292126507bb81cd2007b06fb037c81ca40e720f3d05e581cec13ea06c3079d81cdc0e8206c1079482f04089a0b0f062a836fc08e20521039f81d141c320461044484b04236a07490398801e4018600c5005d802fc0e6a07330018c0cf423e50003837d81be40e520739079e82f2c0e7609f5036183cec0e6e0741036081cb4018608e5069d8000c08be0c41023882a1422f2044f001881d1400e20731068b8259c0e6a003d03a484b4401da025b039f8395c0aca0cc0801ec1d140e720f7f039e821fc0079) (ReplayFast.packedGroup 3 0x77e0d46065b034a819a4089a0659034e819bc0c9209f90753818bc0cfa06550341806b411ee100100e6818d403b608e9030d8324c1e9e068906c9815f4098604cb026380d241e560f8d02ac8199c0c4a048502c98198c0d0a04990517818fc03be05070670812bc252a0e0c80efc1a4c0cda067100cc819cc137204ff04d5812e40836037b000a819440c66061d0307407760eca063903468253419760767087481dcc264a064304e6825740d4606950334811340cb2092f034e819bc0c9209f90753818bc0332067d0339819540aea056b02b781a240d0e068300d6823dc2002063500ed8186c19260f4f02618132c098e))
def a19 : List (Nat × Nat) := [(1,0x1b00d706001e40c2059), (12,0x3c41b00d706a830015008603c8164090018), (24,0x5c02dc16a0af054822010a028), (30,0x1fe0f107303901c20d806b835415e0a8051024811408603000b8052007), (40,0x7f83ec1ec0f107783901bc0d806b828812c056), (56,0x3c41c80e106c035c1800a8051026010c080034015808c038017808003000e), (60,0xad054826011008703c8104072018), (93,0x7f83981c80e106b83541920c605802bc15a0a605102380ac02e), (95,0x7f03c01de08003f81d80e206802f014007c030), (97,0x10007e03c41a00ce06002c010007d03c817009e04d0230104070035017808001c008), (98,0x1c0c1f80f807883a41cc0e406703241800af05682a014408504001fc0fa079034017009e04d02080d4052007), (114,0x70307e03c41d80ea07483981c80ce06483001600ad054026010a07f03c81d00d406802e00b0030007), (115,0x10007f83d81cc0e407083781b00d506802f81440a104902280fc060), (116,0x2520f8067030010007f03c81d00dc068028013c08c04101c00c004000e), (164,0x4001fe0fc07983c41dc0e106b83501980c906002bc15009c04c01e40d006002e0080030007), (168,0xf107083541a00cd056823010a04c), (172,0x164c1e20e106a82b410a04c), (175,0xf107683a41760b0057829811c02e), (182,0x2c983f41e20d5068033410a04c), (185,0x76b2c984a41e20d5068030010a0800280104070030016808001c008), (198,0x3fc1e20bb05782b411c02e), (199,0x3c41b80cd06482b410a04c), (200,0x2c983c41920ad04281f40ba055), (201,0x7e033013008003a01700a004d022010405a018), (202,0x5f029c14107e033810007f03e81d00b8050027813408c03c018008001c008), (203,0x1f80f107603a01a00ce05802b414808c04001fc0fa074038017009e04d0230104070030016008001c008), (204,0x77c1c20d7), (207,0x30015008003f81a008203c01c00bc052007), (210,0x1f80ec06a83001680b005682a012a08503e81d00d004101c00d4052008), (211,0x3fc1f80f107083601ae0d506703241800ad054024811408003e81e40c005c0230104070035014008001c008), (214,0xec07083541a00a80460214098028), (215,0x3f01f00f1070835419c0c005682a010a08003f81f40f206802e011808203801a80bc050020), (216,0x29c0ce03f81b40a004f026811801c00d), (220,0x14e0a083380fe06d028013c09a046018008001c008), (221,0xa083380fe06d028013c09a046018008001c008), (230,0x1f80ce06002000fe07d03c817009e04d0230104070035018008001c008), (236,0x1f80ec06a83001680b0056829012a08c04281f408202c), (237,0x7e03b01aa0c005a02c015a09504281f408202c), (238,0x7f83f41dc0eb072038c1b60cc04041f80f807883a41cc0e407083601ae0d506703241800b705682a014408a04282000fa074030015008203801700a0040008), (239,0x1fe0fd07d03b81c80de06d83681ae0cc04001f80f807883b01cc0e407083601ae0d5067032418e0c005b82d01600af05682a0144092046022810a08003f81f40f207403001700ac054027811808203801b00d405002000c8038010007)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44d087d825340346002d0000827e400060e6f000382574197603ed00118133400de076b03db81fbc0fca024d04448324c061e093b018484d9c03fe133b09b2815bc0a5e08a504dc81f8c16360f2b00da806f409be04a1025682e641752049f05c4828bc170a0f3505c182dfc109e0bb105d6800440056007305ef83fac00b207a08037c1334129a0cbb0226843ec11a6006f03be82e2c268607c9074b802f41eea085103ef803a429ae07b10068837fc03bd006f8266825341976044d087d801bc013600a586498093c092d009b84728234c129a0cbb04e682574125e09f90187824ec061201f9008182c9c01b601db099d80e3c0ade09b9081d82c6c27fa04df059a401be11a604cd04e682154125e085705e48216421f609f903b384c940ee6024d064980c3c0612006f02b7814f40a0a103b058d81dc41372077f02748137c036a01bd04d582ea4117e0efb0008803d417f6002a8037c1d9c12ba01ad00ed8014611ee10008011c00b4000e094d065d80fb4139a0461087d824bc0346000104fc8000c1cde005103b581edc0fde07e501268222400de08a5044f8007c00460ce109d184c840f9a0053003081e840136056f0297814140a0e0f2b0265812bc095a0e0d01d180f32013709cd04fc8338412d6094d065d81edc0fde076b09b381134125e01ff049d80d2419260ac502658038422320e0c8037c1fbc00020e6f0001800b40fca009b059f82224129a0cbb03db809340ed60675000380fb412ba06a303348113421f6092f00ce819c403460ea700cc819f40c4600a502b8815a40a7a052f02a081a240d0e066703f183cac1f1a068109af823dc090a0663031a80604024608d9031c81e84007a06a1003782c14061e0309001580054002607cd02c9812e409ce04df04d580e8c0413041b01e7401be0cda068d03b58190c0cb60695032c843ec125e069d0337819240c5e0673032a824ec0692038501c38186c192604990312818cc0c9a04c30265828bc1456063f002c81a4c0c52006f05f3800540026061f0322818520247088904ae82534029e0209009183722030302ab00c0809dc0552021180fd8322a014b07ef04a6832ec0f6e076b04ae843ec005a000104fc8078426c207e50000827e412ba01e1047b839bc0006002d004d822240fde094d065d81edc049a076b000380fb4139a044d087d824bc0346019d00ff824ec06920c9302618132c041208e7046c81e84014a057d06c9815641e560485024c828bc14560059003782f9c03060015076c8083609d204b8802cc016400c207cd01e680f44136a0b608052c132c129a0cbb04e6843ec125e09f902b58140419c2096b070684ecc223209d500708478c00c2006f05f3802940143001d005040826029e0ce880ffc1fbc129a0cbb03db8273412ba135b058282c2c136201fd807081042029f08f70156809e403060ac9064583324029e02a900fdc0af402ef02bb00bb40786161a07e2804dc1fbc129a0cbb03db809340ed610fb0497827e40fe20ae30272817c4219609b904dd8130c098e09ab03f184c1426c2009b02b4803de0a5e1026804dc1dac139a095d05858026c11ce0f82804dc1fc40ed610fb0674809e41916059906fc817940bc607a10112810842705005180168001c129a0cbb01f68257408c2044d087d824bc034600030000839bc11a6005103be82e2c1052134303e4823941d2e00bd07ba821440fbe00e90a6b81ec401a20f4f00ef833a404a6010d024c838cc092e0105008181214094e04a50263803dc01360f2b01e7820741226054d029780df4074e09e300eec3d140a5100d184728234c129a0cbb04e682154125e085705e48216410b609f90187824ec061201dd00fc815a4020a01030893803dc01ea00d1054e82cbc1eae037b0460807ea03bf08e509a1820a411a6094d065d82574089a092f064983d3c098e0ce9040e8043404f208f700f04077612ba01a7849d80c24262900e984978077410910051846982534197609cd02308113421f6092f00d1819bc033a067100168000413f2000307378001c0c4601a704728014429ae00e90127809340f7e079d04448077c0ad2053d029781ef425320f2b00fb81214271a049f0187824ec061204c300fc80414020600f7006d82cbc06f601fb8706826ac13720ce080fcc042c021a002b00f9c21a41b9101df812682394129a0cbb04e682574089a092f0000827e41cde01df047b807dc03b6138d07a7807cc090a0ce90795808cc1b260213058e407de1c56120680f9c239412ba044d0497800041cde138d07a78121419d20f2b008680df4164e0e6501c5403a611a612d9032282cfc29ae08e5033a825341976064304e6825740d46065b034a811340cb210fb049781a740c9209f90317806640cfa0673032a8188c0d1a00f303df81ed40f3a0889001e81a8403ca057102b4814f40a5e0541034481a1c0f7a1299079581a04268a048502c9819b40d2600e906e4833a41aea086909a082c140c3a00db0187818640056132b008583fa4239a01048074c0434055a00e90082807a6058202a880f2c2534197607bf04728234c12ba092f00ef823dc268a01db07a7833a4021a027900f0c03a4020a02c306454077e161a07bc8028c24bc00a20889044381e9c007a082a8028c25341976092f005e80144049a0c6d03e5807760b2e0ae30272817c4219609b904dd8130c13560fe700d7c4c140bc50051846982534197610fb04978014401e607cb001e81e7201e708e504a6832ec139a095d04978033c16a6010302a080434034a0ce907a74014611ca08d305238014c021a027909908041402060c8b000a803cc019e07cb0272817c40b32106300288178a034f08d3033a8253419760461032d843ec125e067103b384c940ee600cf01268069c0d42077f059f8510c0c8a076900d7818e40eca01dd00ef814f40a820771098980a8411ee02b3015b852fc191501df83b481914125e10fb02308234c129a0cbb03b384c94034e077f059f81a84049a068d087481dcc0cea064304e68257403bd) (ReplayFast.packedGroup 3 0xd18186801bc23420855042b82534125e085d047b803441b920f1d0035821a40f02034b001e830f40f36088505b182fc416d60cc90015804140206013d04618003411d600f50603403460f1e08d304fc8043404f2014f00828322c0f36059d0571813940be2110700734026e197a078c8037c468411a610fb0067801bc020610cd0519401ce11a609f909ec801bc0f061345001181ef200df11a10469843ec129a092f07ba8033c0f1e010304448043403f20f1d086b80c3c007a0b0303cd807340f19005988d081d8c240e139f02638008c049e024d067781d9a0047095f090380abc01aa134501508081c16190011842a824bc10ae0bc9042c8216c08c2))
def a20 : List (Nat × Nat) := [(8,0x1c807e03e01e20e907303901b00d706a83381920c706002b415008a04302141000790340164032007), (17,0x7e03841aa0d0066830010a08003e81e40e805c02080e005a020), (40,0x30010004f0268104070035016808001c008), (44,0xfc07083601aa0d006703241800ac054021410007d03c81700a804101c00a0040008), (55,0x7e03c41d20e607203841b00d706a83381920c005602a0144098045021810a08003e81e40d006002e011808203801a80a4032007), (57,0xfc07883a41cc0e407083601ae0d506703241800b405602a0144098045021810a08003e81e40e8068030017008c04101c00a4032007), (77,0x7603841aa0d0056021409802c), (80,0x2680b403a016407803801a8090032017), (82,0x7e03e01c80dc06c03541880b404a01f40f2054), (104,0x1f80f807883a41cc0e407083601ae0d506703241800b705a82b01500a204c022810c08504001f40f207403401800b8054027813408c04101c00b005202000c8038010007), (116,0x7e03c41cc0e407083601ae0d506482dc14408a04281f80f8060), (121,0x1f80f106a83241800ad054028811408504001f40f2074034017008203801a80a4040008), (123,0x10007f83e81e20ee07683981c80de06b82b414407e), (167,0x4a41f80f806702000fe07d03c81d00d005c027813408c030010006401c008), (187,0x29c0ce03f81ec0ee05e028013c08c00e), (192,0x11907e03e019c08003f81f40f207403601a00b8050027811803200e), (211,0xfc07603541800b405802b412a08c042810406a02c), (215,0x2000ff07b03981c80de05f02ec14407e), (238,0x7d03b81d80eb06d03381980aa04501a809e04d), (240,0xec07083541a00c00460214098040), (242,0xfc07c03b01c20d506803381920c005802b414408a04282000fe07d03c81d00d005c0230104070034014806401c008), (244,0x2f80fc04001fc0fa07403781b00b803f), (249,0x2500f10748324070030014805c010007), (251,0x6001f40f20500268104070030016808001c008), (252,0x14107883a419209801c00c005202000c8050010007), (253,0x14e06701fc0f6077028013c08c00e), (254,0x7e030017a0ba05a02700fa035), (260,0x7b02ec1700b705902bc12c036), (262,0x7b03841b00d706902580be056), (264,0x5e029c0f806702000fe07b03c81d00d0050027811803200e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7503a781c0c0d9a11a703df82f0416f20bc705d980564037a08f700fb8223c11160ce104dc82b3200df094d065d8273412ba001f042e839ec089a092f04fc824ec061201db099d815bc0a5e09b9081d82c6c1e5611e102748137c095e04a10256826ac093e11ff0517801bc00f707030366847c41929006f842e839ec11ca092f00678510c0206152301e680434238e0d75094b4004e129a0cbb04ae8007c10ba0e7b046983fc411ca09f90226811c408c20d51062a84acc161e13e5087d824bc00260f75090381d3c0e0607b9036681efc021a016305ae82f0400d60bc7003e800cc00f60159064e823dc27ee015b0263814f40282047c800fc1d7c0e46137e8009c2534197609cd042e839ec11a60ff10226843ec125e001306358093c049a06cd05e082f1c003e0497024f8076c090a0059829783caa003f094d065d8273412ba08e50497827e40996008f04dc8139c15c60ce10283825ac0ade13fd000ec40dc2679001384a6832ec139a085d073d8234c1fe2044d087d824bc01e60703036682f04178e001300478324c061201db08f8815bc196d001384e6821741cf609f904dc8139c15c60ce1028384784111e056f00f240046129a044d06a88000413f20471062a84acc161e13e5000c843ec125e01a300168197c00060857042a82f240022001303f781f940f0e0889000e8133400b207b701268007a00b3076b046f81134129a09f901868293c272e04a10452825ec16360c3d02b7800d403c2006b0021c23dc1fa9001f83f781dac0f6e0c93018784d9a003b076b03c38237c129a044d062a81f94111207ef042c8216c10aa08570000827e408e20461095982c3c27ca0019087d8068c005a000307378010c003a07b701278092c048e030d0677832ac09320e33026381214090e07e30795823dc11060203048980164114a001f04658233c15c6132105d481fc400be0baf05788427c182a0b7704288327416fa119700a98072c027a0bfc802cc216410b60ac9072483724198a0c9c800ec1dac0f0e08df04a68113418aa07e5044481fbc10b2085b042a8215c000209f90238811841aa20b0f000c843ec0346002d0001839bc003a030d002c822941142001f04658233c15c61397099081fc4098e005f03f1801bc0066006b0156809e403060211077b401be04060af1077b80ac4056e120306408322c193a0255060a401660ed608df04a68113418aa07e5044481fbc13f2047102308354425660b0f09f2843ec00b204c704af82c0c1b06049d001a83cac0942006b029682c6c03c205f100a781fc200b3076b046f822240fde0859042d843ec0fc608f704418080c1e1e0bef05f9830bc159202a906458480c1b92006b04938017c006613e08021c1fbc0ed6136109af81f8c040e095f00f0400760f0e07ef03b58253427b207b709b384d84061e0b0303f14004e0022085504978215c17920859042d81184089a10fb04a68068c005a000104fc8000c1cde0007046984684003a04cd000981df426860799005e83dd40fbe07c9007480c3419de13970611825ec00b20c3c8009c004c00de004301278093419de00728037c468411a6044d087d8253413f20f750903801cc021a030d003584e5c006a123a8021c468408c2044d087d82534125e09f903c782224017a0785002180c3419de0a4f09cb8120c094e04a504bd826e413760c3d04d580eb4076603cf01e68106c1ac900438469811340f060c93006780c3c03f201028009c468411a6044d087d84c940ec60773090380354021e139f002181d9c049a00128021c257c0ec6044d04a6827e4061a0c3d06c180d2c1e560b5b0296806b2002708d30903809fc1916095f01578044c021600d5087d827e40ece0c930187800ac27360013087e8010c00de005100d6401be0ece00a304948216410b6085702b7814fc0a5a103b015383cac0efe028b014780e9404b20a8f01ee40076002211a1046982154125e085705e48216410b604610226843ec0346002d0000827e400060e6f000e81df41052134303cc802f41eea07df03e4803a4061a14d703d88271c00de058b0677832ac093204c702428129c094a081d0795823dc1106054d05b582b24266e010506ba8383400eb042701cb401be11a610fb03be83dd40f92030d09a1820a4089a094d002c830f416060885040e823dc1e1e0b6b056482d8c17e60c8b00828040c00d60cc909018095404b208eb007a8034c00660e3e802cc2e2c1d2e085109a1820a40efa08d3087d824dc006a006b0086809e40306010500818322c11d600f5006980b1405860f5700ba804f4028e081d001ec131c08f5001d80088468411a604610226843ec129a01a300168000413f2000307378001c00b2006f001e8097c049e024b0123801cc061a0cef065584e34098e048502508129c094a0075090380354021a01f906e483b5400d6001d0030800d4187a0e2309d08103c13ae09d501e4401d61e56091308d08216410b6085d08fb81e3400ea0dc900358017c0696009786098012200eb078f044483cac12260859042d8215410ae010d00c182b24020a01030440823ac00ea0cc9007a804f415de005f010f82ffa00eb079b02f88441c20d9007388d08234c21f6094d049784f640f7e078304448481c03f2030f07a782c0c110a129905b5400f6000e000107378000c005a09f900d1843ec11a600590037819040cea11a1031b8216410b6085703518196c0d2a0669022681964125e069d0337806740ce206490753818bc0332067d0339819540c46068d003980c340c36009b090380354268a00230086809fc055e01f9032580a940cca0dc9078e83b5400d60c8b098580a84003a0927048f8017c00c2063903d2819140fa600350019801d40b3a06890103818740c56003d031382a84151e0631034981a0c0d42081f059f80a3c0576028d015f8025c0d0a018b0327818f40cd60616804dc27e421f608d3002c801cc061a044d006881e34013604c70296803861b060f2a8068c27e421f608d3002c81e3c111200bd03c28034400e5) (ReplayFast.packedGroup 2 0x143f01878040c158a010b00868044c0072002b06e48028c015a091b049481e1417760b5105df822dc14e9007d83a682134175e0b9d05bf81e24098604cb09c9401be061a0a4f09cb8120c137209bb09c84004e003e085d073d8234c1fe208e504a6811341aa209f902388315425660b0f09f2843ec125e09cd065d80fb4002604cd005280c2400de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14c08037c3c6c253213f6801cc007c10ba0e7b046983fc411ca044d087d824bc13f20789037f81d340d920c03060082f04178e0f3f0428801f400de078300528033c049a) (ReplayFast.packedGroup 0 0x1f61372))))
def a21 : List (Nat × Nat) := [(8,0xfc07883601ae0d5064830015008a04302141000790340164090007), (9,0x7e03c41c20d806b83541920c005682a0144098045021810a08003c81a00c005402400e0032006), (14,0x2820fc07603001680b0056827011808503e81a008203801800b0052008), (15,0x7e02140f8006), (28,0x1f80f807883a41cc0e407083601ae0d5064831c1800ac054028813008a043021410007903401800ac05401c00b0032006), (30,0x7083541a00cd065031011804c), (33,0x94813c09a030016808001c008), (44,0x3c81e20ed073039015a0a2), (55,0xce0660300168092045021810007d02e011008203801a00b4040006), (57,0xf1074835419c0c906002d01580a8051026011408503e81e408203801a00a4032007), (58,0x7702dc1600af053023807e02e), (61,0x1b40b405102781380920450218068006), (62,0x3841bc0d806a833413e060), (75,0x2900e406a03301900840340160094044004), (112,0x1d40e607203701b00d50620288128054)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed0217853d20283092d0551823dc132e099d036384fbc0d7e095704aa82b8c0be210cb04c0813342566140d044681b2c27da042507d2400460daa08d304aa8256413f2014102728004423f206e080a0c269c132e092d04a98255c0daa06c7037a8267427de02ef04e68014c1352095906158535c25b200cf03658298c00be013d80818048e1e56011382868043e08ba054f02cd8041606be0f0c8081c1214073e0eee8029c2a7c16aa0f750520400560822038e8008c222410a609cd04968265c133a06c709f781b5411ca08d3037a81afc12ae095504a982b8c09ca05f1086582604099a04c7095982a8c11ee01f7000881b3c0066052f0795812141d0a0e05000a81184264200530030803a61bd206ca8019c3e2c069e0cd28008c273405de134f08b740036003201a300ce800b40006000107378001c00220a9307948299c185a08d304c68264c132a099b017780034255e13f3054f800cc08960589024c400ce1e5200e7055d830b414ce0a930a4782a44153e099504cd84fbc11ca09a504c88263c132609a304c6803a41bb20aa3043f823dc00660727006780a1c01b60701007a83cac08ba12b302a7812dc12e2059b050e803de23260708807ac15fc1dde0d6b02c780fbc01e703bd01a780eea0067098f04c983a14156a045d001983caa01d30f29007382aec185a0a6705498523c1522099504cd84fbc11ca09a504c98268c131a09f9024e81264015a04c702bf83cac1546087f047b800cc0e4e00cf006d4039e131e0993022d83b9201b70aa3054982aec1e8a08f7002f80a1c157d00ad82868117408e5005f8489814bc26c5003384e682b8c00b609730384846fc167207010009c0df41bd1000d800882a4c185a02ef0000839bc1e52099504cd8299c27de08e504d2826441346098d000c8234c21320eb707e28426c0346019d00168001c10a60bc304258046416ee0b7d000982a441eea00d5090382a7c081e010b0086809fc055e0ed50036801ac14c60869002f800d40066005b001580ee40e4e024f02c083c8c04ea0255078c8427c001a0851045a822cc2371006f87d782c4a002700110549830b405de0001073783ca4132a099b053384fbc11ca099304c68006411a601a30016827e40006001304c082b8c0e4e006f028a8112c08e60e45024e8126408c20abb02668131c0b1208890551807340e09006f800882a4c0032002d04698299c00020e6f07948000c00260981057181c9c25b20a63061680bbc29ae070104b882734131e099300ce801bc08d204b702cd8164c1e56054d01be80e6c078e03988037c00441526001900168234c14ce0001073783ca40006001304c082b8c0e4e12d90531830b405de14d70380825c4132a099b09f782394131e099304c68068c033a138d024e81264099a04c7055184d14015a045b003782224157500ad84e6827e408e604bb025b814740a1a04e909f48164c19160f2b0171809e406fa0d750a48401be15760f29038082a4c185a02ef04ca8266c14ce13ef04728117408c200ad00e6801ac1aea006f054f4004e000209f90009801260a2a10b68009c4acc00220a93061680bbc00020e6f079482694131e099304d18006411a60a6700d180674005a001306ec82a8c009204bb055a812dc09c60727055d8535c25b20f4503808298c0b260f2b0489814bc0a9a037d02948033e05220d4c8024c376415460a93061680bbc1e52099504cd8299c27de08e504c88264c131a08d3022d8118415760889047b802f403ee0a63002d81c9c29ae07010056801ac1aea0049024d801bc0e0a00cf00e68040c01a701870068c2dac011f014d0664401be139a057f065083cac0a5e054d01be801ba00930a9305338239400d60abb0444802f414c608d30616823dc03ee02ef02668124c039a0a9f065080eec07ae008f01258091c009100ad847b8043403060ac900828040c199208810475803d428e10049854f8214c15260a670472830b42132109b0036801ac00be0ca1002480ee4182600db0145807bc1c9e01028047c2a4c185a02ef046982aec11120a67047280734153e08f700a7801b400d60ca101dc8036c020601bb09a04004e256609cd000882a4c185a02ef0000839bc1e52099504cd8299c27de08e504c982634003208d300d180674005a09f9062a811c41aa2138d024e812641576046102668131c11120aa3005e84d1414c6001302bf83cac0a5e005b03938535c029e07010035835d40a9a037d0650801be0736096f01c64016e09ca059707e14004e15760a93061680bbc131e0993038281634039a0e850615400460032002d0000827e400060e6f04978253421f613e5022684acc18aa047102308004404c2009b00378023c0c0609f9017380bbc0fe2076b03f281e1c15c604e508658222411be08a504dc8369c098e130503f18016c110608f705fa8004a0137085d073d80bbc003d006f8497801bc011f07ef03be84d0c05d600bd007481f7a00df060304fc80bb405ce02ef03f882b8c09ca09b906d384c1400de0e1d002d401be139a00f702be4016e0ed607f102a9815541e9a07a109c1816440073042102f14004e0fe2112307c481f34084211ea8008c2534089a0d510000827e408e20c55095982c3c27ca0019087d824bc10ba01a300ce800b400060e6f0003800441fe20e7b04728234c003e0013001c83dd401aa1207008680abc1b92120f0035800d40066005b0186830f41606097b04ad83c6c18fa0ae309cb8080c23c204cd015080a8c0522024f09c680a2c1c46048502508103c13b20f2b02838267c23fe056b02b78077200b7085d073d8234c003e1207013f8042c11ca094d0226811c418aa092f038181ee40d9a07bf060282d7417820c9d05e383cfc10a2006f026680294061e002b00478026c015a005b013a82eec049e0247024f8028e090a0bbe804dc1b340f720eed03da4023e117208b104458070c00fb08f700fb401be0e06092f036682f04178e001f042e839ec089a094d00378131c00460b03012780c24093e04830250801f423e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x95504ab826740daa06c7037a8234c11ca13ef01778004415220f750a4780354240e06cf09578103c0216010d078e83b5400da006b03658298c10d20061001a8271c0056039b01888153c0a9a0cfd009ec162428790011836a81bd405de092d04cb826740d8e13ef046981afc12a609cd00088145408960537002982a7c27e60f7508b74014e121e058901a28142a002309cd04fc805040daa06f50177824b4132e099d036384fbc11a6095704a98269c00a6001109578523c0066053d0297815040279014184aa825640dc2045b0a19404f6125a0aa3043f8265c133a06c709f781b5411ca06f504d48269c11ee014106158033c050e06cb009e803b6125a0c2b036381b54133a095704aa8269c0da6) (ReplayFast.packedGroup 0 0x8c265c125a))))
def a22 : List (Nat × Nat) := [(6,0x1f80f106c035c1aa0c906002a011408603c81a00b2048), (8,0xfc07883841b00d706a83241800ba054028813008b04301e40d006002b0120070019), (9,0x7f83ac1600af056829811c02e), (10,0x7e03001740b405802b41540a404e023007802c), (25,0x1d80b505802b411602c), (28,0x8003fc1f40f606f02ec0fc03f), (36,0x7883941b00d50680324110048), (41,0x3b01d00e506a831016a0ad), (45,0x3fc1c20d806b82dc126056), (47,0x1f40f1075832815e0ad), (55,0x6c431082e808403a), (62,0x6001f40f204f0268104070030016808001c008), (71,0x29c0ce03f81740a004f026811801c00d), (77,0x1f80c004282040f2006), (81,0x74306b83541a6072), (86,0x78839c1b00d70680324188048), (103,0x3f81f80fb06d02e80fe07d), (104,0x14e0a083380fe05d028013c09a046018008001c008), (105,0xa083380fe05d028013c09a046018008001c008), (109,0x1f40f1075836819c0cc06002b411408604202000fe0380180080018008), (115,0x3841b00d70678324126056), (116,0x3fc1600aa053023811602e), (118,0x1fc0f106002d81600a8051022c10c02e), (121,0x3d01700b505902b4128034), (122,0x1f40f306b83541a40c005a82c815a0a804c0250070034), (123,0x7f03b81800b605782b414c09e04982380fe02e), (129,0x1f40f306b835416e0b5), (130,0x3d81dc0e8073831816e0af), (135,0x3c41d00e706b832416e0af), (137,0x1e20e706b832416e0af), (145,0xf207883a81c80d706482dc15e0a2), (158,0x1ea0ea073035416a0a2), (160,0x1c20d7068032411604e)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x8c11c4094200c1074880e04127603908006c0064033a002d0001800041cde000700068269c0021
def a23 : List (Nat × Nat) := [(6,0xfc07883601ae0d5064830015008603c81a00b2048), (8,0xfd07603981c20df06c035c1aa0d006483101780bb05802b414408c04402140a8048)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2715 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2715 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2715 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2715 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 39, outRef (256+i.val) < 2715 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 295) : outRef (i) < 2715 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 295 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 295 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 295 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 295 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 295 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 295 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 295 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 295 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 295 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 295 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 295 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 295 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 295 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 295 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 295 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 295 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 295 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 295 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 295 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 295 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 295 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 295 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 295 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 295 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 295 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 295 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 295 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 295 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 295 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 295 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 295 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 295 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 295 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 295 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 295 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 295 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 295 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 295 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 295 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 295 → wantedMask (newAt (2496+i.val)) = get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 295 → wantedMask (newAt (2560+i.val)) = get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val) < 295 → wantedMask (newAt (2624+i.val)) = get4 s24 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 27, newAt (2688+i.val) < 295 → wantedMask (newAt (2688+i.val)) = get4 s24 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2715) : newAt (i) < 295 → wantedMask (newAt (i)) = get4 s24 (i) := by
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
  · by_cases hp21_32 : i < 2048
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
      · by_cases hp26_29 : i < 1856
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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
    · by_cases hp32_37 : i < 2368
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
      · by_cases hp37_40 : i < 2560
        · by_cases hp37_38 : i < 2432
          · have h := newPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
        · by_cases hp40_41 : i < 2624
          · have h := newPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases hp41_42 : i < 2688
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := newPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8111
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8111 < 295 := by omega
    have rr := routeEq (i-8111) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 8111+(i-8111) by omega]
    change Replay.Sat f (wantedMask (i-8111))
    rw [ne]
    exact good _
