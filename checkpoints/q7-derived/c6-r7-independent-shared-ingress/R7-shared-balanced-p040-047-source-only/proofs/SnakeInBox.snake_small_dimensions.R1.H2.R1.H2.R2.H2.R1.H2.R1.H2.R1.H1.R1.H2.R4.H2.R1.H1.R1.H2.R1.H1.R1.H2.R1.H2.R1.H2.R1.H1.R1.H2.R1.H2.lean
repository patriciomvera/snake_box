import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x109841e23c8ac62af9aaf0be02f90be82fb0c3c303293c3592375aa1257c2260890221258c220087c21e255c21d0870950239811a0464117045811523a08e704508e4044c8e21c402c40b142d80b385cf08041fc07e41f507d01f307c85b603d80f203b454d15300ec03ac0ea15280e9 else (if page < 2 then 0x374cdd21e08b723724ee02decdc829e06f13afca7629d0dc7295ca56370ca551c18a68299c6ee3940a6636c0a5236bdac91600939165458116185c7172c96925adad66b20dc5144c8cc1488519155855515688fe3528d496b1c45d11d446612c096512cc96012bdac60f5c3d80fc43dd else 0x45443380cf033d0d103400d91152450105541510934245049412026a099c266426c265097825d422d08a051813f04f413c04e104e04dd04c6bd1aec6b85ad76b29ab1200c8112030806349885c347c8573d54c831ef8c673950f561f00c8139807bd3198ee2394cb733c347862e08b80)) else (if page < 4 then 0x4ba5b1c6c55b0d4d9d362167859f169c5a1174c5d7428536417613636c6db146c31ace6ad12f614b453814c856315845694bdd2f315992986c4dafe6bb9acd498448e12584c212f9b0a6bf5af66b65acc47bc3fa40f83fb0ff04090ff44044609188461918145f117b6bf1ad86b2dab2 else (if page < 5 then 0x6bddacf6ad484521008654e612864a153904e3d3914e392621f19370495d255496536b4949260497936e4db12534f013d947c51e4478d3d71e4878d47b12fd47891ea47a53bd47a1b066b106341cd47281ccc7274be472f1c951494bd11484da47321c9914d1cc5365453072d4ba9147 else 0x6cc1b2b6c99b1e6c5db0f6c09af06b99adc6b40d013408d06341528d53cd4bf53b150b5420c99325cc9449a52713258ca449bd26853bcbaa47f0b9c2e911f547e4b9b53c8ba647e0ba352a0ba56cbd4c3435caa14590a884580a875330a93457ca9145714a62a4915d6c75b166c39b01))) else (if page < 9 then (if page < 7 then 0x3be0ef13bd4f173c40f123c553db4f754f45798ee84f195e73b9d3c5537d5806cd1b316c9db1f6c61b106c0daf16b45ab73a74eac3a9ce9e3a8ce9f4e753a13b04ec24e7959f39d8e824ddce754dc937639d137139fd37552cd37337e8deb37c130937a93035624df54c1d4ab37d157c else (if page < 8 then 0x5c7d81c606d71e15cc56d5b5057260056d05b3d7fe5b38ffd3fcd56d40054803fe500252055ce401d486559cffb400d4825741008521d569403548b55b95cc6ce1b366ccdb216c69b056ba5ad34fb8f463d08f3f3cf8f5d3d7cf605435b376cd5b2d6ca1b196c11ad23bc13cc3bf4ef9 else 0x5f019075efd7bc2b6cada6420ad86418ad764109f727e09fa281ca002ab8aad2aad7325cc497b5cc097f5cbc97e5cb98d6631d8c224609175ba89165ba56e824558c35b9891963016e562fd7581a906a51a986b41ab57ff60757fc607c5e117745dc5c917225c845e0177d820176d720)) else (if page < 10 then 0x65959173ac0eb53ad0eb13b3cecc611184a610cecd611d8f46104ed061258f66109848657984563c997338e4e3a38f8e3c3a1d82760a98e2638cd9a3648d94365980a37f4e03658580f633194b654cd613581950653594c3098c2730f8c3432c17de63718db5eccb3b2d30b465f057be else (if page < 11 then 0x5f959cb5ed11c047051cc47192055f217c566e920067b99ed5d8d10d445511145b516b67210af5cf173a42b573942cd73867250b25cdd9c6671507166e50695bbd06f5bb99b541b96ed66cd9b23f3cfcc3f24f4f3d2d86e3da592f64acf6b64c197664b0f023c10f273ca59196175918 else 0x4f493d168053eb4f9da044fa186568d9a006931a0268d13af6141856613d9e3678185268cd3b3613985468f93b06145a314d1534e4d2d83060d182f675982d674d9d25fe52e14b2d2d54b352d34c4d813605931260499c0605581066f59bc6895a24688d22a48f52345f9d7e45f8d9d0)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x544551464c951764e1a1764d1a1369d19366855a7f53f192353ed4fe647d5026499a086489a6c53f59256491a0669f54bb53558fa63e59e867958fb67919e763f59e6620d4625195464622da556921a5b4fdd40e683940d50598795041875684541261d9a4168354146939a0f68fda56 else (if page < 14 then 0x57555d85775988576d98657795d757695dc661d59665eda4556955a865e997c69095ac6601a4669dd5ab65f9a446a4d586560d584659d59265a9a385645969564d96b68dd59465bda3b69bd96868e996d68e5a9164f1554556d559555d94455d594069e994169eda8369e5a875415512 else 0x2aed8eb286d8d562f18351b658195fe85446d25b4a6d35b4f5a1168a5a2d9a75a3168e66ada625a3da6366b9a656a319aa66b5a646999a8d699da8e667167a59e199f6971a5f6a2199358c562d58b162a58e599558f5a5757ad5ed57bd5ec663da50664599257255c357095bf57055c0)) else (if page < 16 then 0x2a28a892a0ca8029b8a3b28cca3128bca2d2898a1f25cc90d1ce072b1c906f61bcc5d517245586a7d6886a79a9c58cda9a6a615cb5671a965595a865419a82698547e4ff93d5691da3c4d852e76889a0967e99ec44c908641159a63d499943ad99706570dad652992831499132d7d903 else (if page < 17 then 0x13aca1413a97f01b204e8594560d0f115b10f0d5240f094380f0533a0f012c30efc3be0ef43bb3eb83b90ee0d8c0edcc1d284c3b31b1c3b255a116945a11674599165456d15a45651584559155453914a451914544f513c44ed13844d11333fe8ff73fd0de63564bac2eacaa42a34a8c else 0x2678995263566158548b256d88b154c08b051b08af4d5c8ae22b08ab22a88a9229cc4922948a4285c8a219c867119bc66e19a065d1960653193c64e18bc627184060617d05f117c06cf179165258384fb56c84fa549c4f850e44f74cec4f64b144f313c84f13ec44f013bcd8e13b8c46))) else (if page < 21 then (if page < 19 then 0x3e54f8a3e24f853e00f7d3890e23387ce1a385ce153850e123840e0b3828d823604d7f35e0d7735d4d7235c4d6f35b4d6b3598c063014c022fd4bf02fb4bea2f88be12f6cbd72f0cbbd2c80b1e2c6cb112c2cb0a2c1cb022c00afd2be4ae92b849da27609d627249c327009bd26a49a2 else (if page < 20 then 0x7e01e107241c604740f303bc0d5034c274052c0766dd1b736da1b636d7d5f456b95ad5479427508d4214c9d3264c8d31b4ae52b84abd2164855214484120b481d1ad46b11ab469d1a4468519f466d0e743950e3432d0c943090ba40dd03640d503440cd03040bd02d3e88fa13e78f9c else 0x2894c623184a372d8085e1b906e11de07761b6c7b81b704ab12a4418154c7771dd454f4f24ee91f347943b947c91efc7911e14d3f21acd3121888540da035e0d5c43810b441b0d484c812ec4ac0d4c41513384b912a81e807941e210f042810640d9035c0cc03280c807281c708a01fe)) else (if page < 22 then 0x5c617165f097b95edd6c35b056bf5db176a5ad97075c157345c957235c657155bad6d55b4d6c25af972c5c6d70c5b916cc5ae969d4a90d5b464cad246494dc42a8977242d0664194911529558253894b44639288450d1e0477d137494124f44f91db2b24d573558edf3494a502938b6c else (if page < 23 then 0x69a19f668ad9f3693d9f568a9a29692da1a67799dd67f5a0b682990d655d93e63c58f064598ec64a9914622583e60f585c60d986b60e98735f61824608d8625ee98075e1998e5ea187861c57ef619d8615e957ee616574364fd88a621576d5f257c35eed7e85f857d95ed57e05f5571a else 0xfa0c8443e082314c4485445ca0420f8bd655a89cd282573e38ec9dc19e8e263df9900555955804844140e1d2df4b806ab36846d333f0cf22a7c304656195a68b5a946565a906439911644190f67dda7e69f18e563a19d96761a7563999d769c99c363459c269b5a6a69a5a8069b9a6b))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x2d0944e587ce090bb95c61444a5b58c0d031a0c0070e0c37f3a38f4351ad1192ddd5c80c3511850f8fd04b5188010ec7580a194615e4c2d34ca0c0c486942e283d34756e06651018530150162e20347fe4ae91b03d40d8314a4f2f5d4546a4820fa32c88a0d5e1d5be119c3ce2821114 else (if page < 26 then 0x6d795ca00ec838519c7070a302a10a2c40231f47b11b087ee36a175d2864d9c58648c330a87de2988403518cfb622f55bb21840002bad542552831f58d85174754a6f0f24ef3612c83c202c4783a849351f8c31e5e28cfb51ed53654d0e4e0b44fca4f60e9b341034911405bc3b70222 else 0x6a41ab06941a006a81a306981ac06a019f069008b0210082020408a0220087022408d0214025134839d1394047056957b52754ae3140c511e8c89d226c89a1ecc7731dc86d03b74edb4c5d3b94eed24c475d12e51f56326dc9b706dbdb6d6db1b6b6da9b696d9db666d95b646d89b61)) else (if page < 28 then 0x5ec53223a717835ec17ac4bb07391484b90517c4741b9463108f97cc4f2ce384ee0f4540fc1eb1a596fa32704ff5cd41924af8093164910f1a5571d444d6a21c295b4587040859a053350f4b8d0c845b357dd64325e85da535888b05403920e3c38b0e2802125000780a1c2880a4028d else (if page < 29 then 0xd3d5635d188365338cab5d24f3603485093cecd875c0c02964088c22bd5797516db6e08a4d760b08c7233796dd2df52fc1a70f975d3d6a12f253512e3d2bf5b843280444c7b19b56c60b842be47e8dbd50d0c70323947a5e356c70b3140c31d4c6c02aca3412416b02e7d3f348bc3eb else 0x2f382f637056272ffd2d234d8fc234d41b054fca0342b16a5120848357155c701f819b0b691d60ca807d0664fc43ef99483ce0c981bf886915e8cdf3e403ec3a9827531912463ec8b6429341d91de877941f9741280911209b8b6b48c91c50c28dcc0c6c3511b1979f5120fa8487c350))) else (if page < 33 then (if page < 31 then 0x27e483b2cf935e043977b30a0dae1e7cc303f54d90269d5bd173921d1df08d91a4d62141b161827fd70248192c105cca7219a434517a534a429cc4e500831221a910a559169e16bc09439dc92b01315bc14fc7fb1b7d1612a7429c0a8ccd350c94360e9d78854f049829906902f34bfd else (if page < 32 then 0x4ff0b5429007b5292c2a00c30fd100905200c2028106e55c420bc3ef0ba4a9e42f13e1152032215f0fb83edd4f80c8d2d10cb583b449445750b4f4d3954e4435c1446446946f20d02db29c0a4820c554654ecd3b34ad48d54e8e4d2ce175509a452b0f48d1d0fd41fb30e15b75990b37 else 0x483df51094520ce8fb33efc07f0e1074d6d81a8f6a7510b445975723b409e0bfc30655042760a6cd332d55b750d0826d133142f4b3934f0ac42ea556960a00d54590a08c8f23d155c3e60f8b4eaca534e4c49d3710db20b8881051dcd3d09f97940da849c2028ea21b80dd75131128)) else (if page < 34 then 0x22593791a34f7a56c176640a9028409d79c5d958ae5a4108242050415ae0e0f08e10ec03150d20a9d8d443dd0d143d136043b8bc143b50c1408ca715dc0ea55a90ba81190c7f46111cb27151c20f643da1d389f126c89871f6cc3321a15ba1c2c6703104e6b64e944b4ee86d51b3978e else (if page < 35 then 0x1a6461b0aa82a928e413104c98a61a880503b4d026277561347796141f5d66f1f607d613758ac547469e0f5406b1fcc7991f3c1060bbd93912c85151d1d6fd4cd810536ec2a462c92214cf8547554874854a4a755c2d764284414a011989f62c58b3546d8b0496d8af62b51dd47ac895 else 0xebc68b3e182570189447095525428acae0550d620420d44403114491f9006a01745040cac51b589816753b8893226098e01c804f00fcb2a09bc75d4af56bb0ae42043760c22093cc2f5b7c9e01a206850c7018c599c6ac28a46a85cfc4fd47286b702c42790cd18a8324ca2a0f70318)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x8e863f090d37a51ccbde553460843a969a01f0dd0131864d43f110c049c9e7040c9a3526d49904346a319d13405ddc9e843e41010ff899f43fc0680318dbf1a3c95c3e100de440caa757e00f944901020384108479510403880695d40ccf64ec35f08c012d0521949231c0b05588c31 else (if page < 38 then 0x2a5d3f21a1c3ed2a954433e0942c090865e19813025328a581a2554c32e8a9507e96de3a34f873a40e0d55112b020150ab1958e6f217c19746d952d08f48150b5905a3d64b48419d2bc25388cd277c64662042253e50ed608656ad278499209ccb265d20642082426b41cc18a40816ca else 0x21489bf50fc0e54a2944037191225d4c63e051150f4cb4b1d421c0db0309714028d7295a4c5e3205c0b904107eb2c480be01780a82f6002e2fd970d05fc70202b92562578cd03214c152f28e130ce4e0c207c0ba49c933224c09ef492109a39a07ea5be4c9b4decb8c197cf8c169823b)) else (if page < 40 then 0x193069d0b00afa19ad7ae50c09a50ab0c784fc18bb02857cb5be157017b42984fd0b5138b079611d8c0e30b969b0e70e1e1fa4cc561317cd3b78dac10409c42a60da262898a1589079b209cd275210984544cd9f0508bbb1e68c445d807671da06cd3154bc8510556b5684c100c0807a else (if page < 41 then 0x17cae21ff469702d447b202467f2b9c47d1915611024464308cc09d39757113350fef01806040b816121a4954b4b087fa04952e34b6941e08e519d229949760e41fd1fb07e2082d28327909ae2e580e61df41883370af353047ce28552810ea0bcc070c9e507046441b2cc4c4e20bd3 else 0x6e91bd27451bb67041c2d74c9c4572b9c58708dd056eb9bfb6ec1bcf7025bb5710dc1e7051bbe70d9bd06eddd407055c216ea1cbc6f29c8071fdc9e6ed1ca170148c53930eaf132cb8512c41d02cfcdd93a2caea628cf6c0fb840c018460017ec03e15e074510e868a192064a447003a))) else (if page < 45 then (if page < 43 then 0x7705da076b1dbf75c5dd578c1e7d7871d917929e0c78b5e0f784ddcc76f5df977f5d9079c1d937605e0377fde22781ddce79d5df873fdc0f6e5db9072c5d2c71cdc2a6f89ccd6e45cfa6e01c0070e1d1f7575d12705db8a6e3db9a6fc9c5c7105cf573ddc337555c726e71c8f74f9c4a else (if page < 44 then 0x800e0ad7ffa068808205682de02982da07982060707fba09180320a482ca0b37aa1eef7c19ef97a45ec57c7df427c65f1b7c75f937e5dfa17de5f777a59eab7ca5e9b7d2df8e7cd1f327c59ef27afdfa67a41ed57e0df9d7e79f287c1df237d9deff7a55deb79b9e6c7a19de577e9d82 else 0x870a27083f616f8c062f88bda2e58c021ee86661c887361ca872e1cc876a1d887662ff85aa17785d21788a4a2948aa62e9844e12e869a2d0883e1ac8c4230a8b521fc8a561358a2604483520cf8305fbe7f59fda8355fd48229fd7822e0ab803a0af7f8a015821dfce827e0017f45fed)) else (if page < 46 then 0x892220e86fa2d586c217e871e13384d211f886a13c8c4e1868c3e192880622e84be1918c5a1838b3e1a8852e1a08bd62fc88b21f587461dd8a960e88b9e2088a1a267899a2dd89a61de897a2b48b9a2c3891613683da2848bae22786de1a98a621958b92197866219a86f21c489ea102 else (if page < 47 then 0x863a28b8b0a2af858a30383c610c850a1a4852a23886121b4860a1718c6e27385fe1a3850e20089d21298c562c4839e28c846611e8b6e1f78b06128857615c83d22b783ee12383be0ee851e2468492125866e2158bb612d854e1ab8852148887a23e884a2b68b3a25988662b887fe122 else 0x232f84fa1878a8e23784c211d83d62ba8472218858218187a617c8542204860224b862214e))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0xd923a19c14a0ea1c100401101014302623401805225801f0a80fb20900c0c021422d13d22c20d2b81ed0310120720a71f11b901c01b04f0fa06e0210dd09204b04e0a621718d01d16d01e0a526508716000308929b0cf0f51d027f0011bc06d else 0x2ac03b02b0b80880421a71530610cd0b60f007410610c25924d2da0772c71090350640c30370ae0391350e601305a1100bd19224c2560151441052572130e124f2b722f05518522e12c0bc00f0d51081990c103e0171ba0820a91312ba14915c) else (if page < 3 then 0x528529d2470a00c511e07908c00e1230ef05c17804726702d00a0480070230d807307c0320d404a12d88506806f25a2511400db0d12360c214c2a52540e00f90060540840270412a80452b32aa1a211512011f0c411d09c0ce05d0f4261121 else 0x140e503306625217f0f39699030bb07603d1bf01607e29e1620e216916312e1471c31cd1d42250fe3f70b11013fd0620a113316102e06705b08d11113b10b10a13a06309e0e304309915f0810b31171e21af11807d00911210208010710e06a)) else (if page < 6 then (if page < 5 then 0x1900be08a0970bf04d61b0982150e708e2550951961930b40fc0f61d221d4013f5197ba123f1342071522061460f807515b09b11a10409f10319a0341d81d50ee14b1f02bb25312a0cb1d10e916826027d3fe1b806c1e41df1c206006b05f050 else 0x1b32a91d32622a20ed1d61ee1951280ab15e12225e28e24224a0442720ad29a1b009012b02f18402c0c61fd0650561bb08315d09a0f12660c72230d71880ec07f11963219b0b50dc15705108f09300b02423301a2c31fc04016a13e16f2ab025) else (if page < 7 then 0xb224914f2701890d313615807811c0020001450ba27c25f138139219bd70691b71de0ff0e409602a05313c19d15408b09d0911791f21f803a1ce14d00d1810301b42c60fd25c1940c80a418b0eb0f71000e80d21e818c11415607025d1ec20e else (if page < 8 then 0xd01d715915126404603f0b02842050da13712f0b920a02802010f0591820b710d0220081f903607a2690f221a0191b20df0a21261cf15a0a31e925b0382450cc21f23c0de1131302a626e0290711fe1fb0571480580ac1c51b623b2271b107b else 0x3c3f804922115529004c3ff16c20805e5d65d72260ca0c916e24328123d0940860851f422222011627b0d6))))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x7e4483d21c1f99a195d719de61a9183f4a708d9559cdc2bd651f5a5735f0244355014a2ade9061ef0c00e0401d071487843311cf216cff188220e037134b665c2c52cae319e82b0942fc39025b5009b4 else (if page < 2 then 0x554f131ca8701e52e1b71b4f5480732a421731832841900107408c06aca236cfc5886934ce01dd034061220cb3368617b5c77256114893690325390006c144ea16054a5868ad2c5fa2396e3407a24145 else 0x4ed3e17c4e3d9b27c87c7ac7554530331bf38df8874665b1c65d61d1102f080130358e769de37cbb46cd267c854795d33d384f1a64ce08530166796953535364b76813d0207b02e078189257c45334c3)) else (if page < 4 then 0x6a0e56492f0b81a2552162d2e014823e5e3570742d1155e9566303b435894d8633f9a7344ee1589677dd205d50275f50fcaa56200130a66e988271ff018841d9d543e0e8358f569642e8871a09a1242b else (if page < 5 then 0x875430a1a335cd46b9af7d1b91912637a1d10dd07cceb2904f5a11087576875dd8761d2d57320089220b9219b68751d550c832e0222985744c5360607b8c17a871358d51ac4b308721651c468c43898a else 0x3ea1d8761d8761d674b28761d8761d8761d8761d50a0c03e14875443b50c8761d8761d3b0ef3740a339745784047ddb7f5b853d84861a11e1247f21d6f61d660994503c105c83a9226cc5a0da1d8749e))) else (if page < 9 then (if page < 7 then 0x3ce1d8740158046079086a9c4875945fde07056a3261d8761d8761d8761d1e61d8761d8748b8761d8761d6883d5491912a1d4a5325dd904c45e8753f8761d045866361d6ed578761d14566875ec65a1d else (if page < 8 then 0x875cb58d4672a1d79d9b8761d876058759c07d1387578091818761d765878761d87506874ca8761d415a98761d8761d875177f979458e75f52d43804771993a21d8761d8761d8761d7161d3a5040ea1d else 0x49e1d825d370c3e8761d8749b874345261d8761d14c500a4278761d8761d70a0f39a1d56604866037521d4b21d875e26b61d04a1d4dc2a15e1d8761d8758009a1d875f10b613495237da1d8761d8761d)) else (if page < 10 then 0xe1d429b18061d8761d8761d8761d8756d875bc875ce8761d8761d7921d2c15b031fb8757c2050b6c17260991760a01c0311605c4d097444fb27e1d1561d1bc5d8756f6fa1d2f21d75a1d82d708761d else (if page < 11 then 0x8761d8761d44842874251521d8761d2361d8761d8761d8747f5048c5f88f875cf2621d8757b8761d874f02f61d01d6b8761d8761d8761d8761d87617875718761d8761d8761d8761d2f9f78761d82a1d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8746e8761d8761d8761d8761d8761d8761d8761d8761d8761d1b1938761d51e1d8761d)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 14 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d)) else (if page < 16 then 0x855093861d8761d8761b3921d4aa1d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 17 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d4ae1d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d))) else (if page < 21 then (if page < 19 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 20 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d)) else (if page < 22 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 23 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d842118761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x8761d8761d8761d8761d8761d8761d875538761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d4e61d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 26 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d)) else (if page < 28 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 29 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d))) else (if page < 33 then (if page < 31 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 32 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d)) else (if page < 34 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 35 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d28e1d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d3de1d8761d else (if page < 38 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d3e21d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d)) else (if page < 40 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 41 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d))) else (if page < 45 then (if page < 43 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 44 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d)) else (if page < 46 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 47 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d4a21d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x21d6b21d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d))))))
  (v >>> (10*(i%64))) &&& 1023
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x3680f405a00df405a025006d680b4056025af05580bc0575602f01680ae521199401a007003001480980480089402a007003001480980480089402a00d003001480980480089402a00d003801480980480089402a00d003801800a404c0089402a00d003801800a4048008a903480c4053a4052025004d480a404e025938456a414e029013d380dc04e007ce037013801f380bc04e007ce037017809f7017809c00f4e029013801f380a404e007ce037014809f7014809c00f780a404e007dc05e029013f20350148097280d404a005a5016809400ba80b404a005a5014809400b94052025002d280d4052025ca03501480975014809400b4a02d0148096d014809400ba80b4052025f205901c80663005801c008003201600a00223009801c008003201600a00223009802c00e004001900b00223009802c00e004001900a00225c0ae03700bcb815c02e0079701b805c00f5c06e017003ee01f00b801e5c032017003d700c805c00fb806402e007dc03e01900bca815402a0059501a805400ba807402a0059501a806402b5406a01900aca806402a005aa01900a8017500c805400ba8074032015e806402a005,0xd6e0d400d130ce40cb50c860c700c0c0ba80b440ae00a7c0a1809e909bb098c09760947091808ea08bc088e08610832080407d607a9077c074f072206f406c506980669063b060c05de05b105820555052804fa0496043203ce036a033b030c02dd02af02820253022501f801cb019c016d0140011100e300b400860059002c0000) else (if page < 2 then (0xbd02080f406bf408203d01ac101e80d403b0407a035016fd01e80ec06bf408203d01dc101e80ec05b0407a03b01adc81e4072029f20390148066e40f204101cdc8104072029f204101c80a6e40f203901adc80e406a029f203901a80a7c81040720358203901a80a7c80e406e019b901c80dc053e4072037014f20370148067c81040720378203901b80a7c80e406e035e406e035014c101c80dc06b37094cd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00e006e02600b5b80dc04e017ee037019805edc06e033013db80e406e0279a84b66a129f207501c80d6680b401e00e006a0320120052680b403a00f00700350190092680b403a00f00700350190052680b403a00f00700350120053a80d404a015f406a02500af501a80cc02bd406a033012f301b80d4067d80dc06a0339784a65c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003b780bc04e00fde03f017809ff01780ac01fbc05e02b013de02b013803e5a1299602b007803001680a804800c9602b00d803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800c,0xe6c0e3d0e0f0de10db30d850d570d290cfb0ccc0c9e0c6f0c400c120be30bb40b860b580b2a0afc0acd0a9f0a720a440a1609e809bb098d0977091308af084b07e707830754072606f706c806b2069c066e060a05a6054204de04b004830455042703f903cc03b6035202ee028a025c022e020101d301a60190012c00c800640000) else (0x1e40d2059024d200d0058028012408c044004520190058028012408c044004520190068028012408c04400452019006802c014009204600452019006802c0140092044004648164092009c90348164093920590288127240d2049022e48164092045c9034812408f92059024811f24092047022d9024811c08b8e057023801f1c09e047003e7027811c00f8e057027811eb813c08e007ae049023801e7812408e007ce04f024811eb813c092047c502a811400b8a04d0228016a813408a005c5024811400b54092045002e281340920459a0490228016a8134092045a084de82135a084be8212da084a682119a0030008203e01e00e0060020a0030010004101f00f0060020a0030010004101f00e0060020a0030010004101e00e0060020c104081040630204101f80870408203f018c101f80e40430207f02080fefc0fe03f017ff01f80dc03ffc07e037017ff01f80ec06f7e07f02080fff810407e01ffe04101f80bff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc076037fa03d01a80b6f40fa04101efd02080f403b7a04101e80b7e810407a02d,0xced0cbf0c5b0bf70b930b2f0acb0a9c0a6d0a3e0a0f09e009b109820953092508f608c70899086a083c080e07e007b207840755072606f806c9069b066c063e061005fa05e405ce05b805a2058c052804c4046003fc03cd039e036f0341031202e302b502870259022a01fc01ce01a001720144011600e800ba008b005d002e0000))) else (if page < 4 then (0x1840b205702ad5c29f570a6d5c293e40ee05902be102f81640af5606b01780b0057029011802d5606b01d80b0057029011802d5606b01d80bc05802b811802d5606b01d80bc057029011802ddc0ae04700bf702b814c02f7c0ae053023eb817c0b2057be05902b805fb817c0b2057aa853eaa14daa8526aa129aa8467c81d40b2055aa03500b805802a8148088014aa03500e805c02c01540a4014aa03500e805c02c0154088014d502a811402b740aa04500aea81640aa015d503a81640abaa05d02c8156e81540a6015e605702a814e9e14da785069e135a784a7f81bc0be04fa703380bc050027812808c00ea703380dc05e028013c08c00ede04f025803e7812c08e00fa685269a141a684de9a12da684a7e81b40ba04da601b00b8050026812808800ca603300d805c0280134094044a603300b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c026812808800ca603300d805c028013408800ccd06581340979606b027812f2c0b604f025e581ac09a04bd604f026812ed813c09a04ba485069212da484a692119,0xcf10cc30cad0c970c810c530c250bc10b5d0af90a950a670a390a0b09dc09ae0980096a0954093e0928091208e40880081c07b80789075b072c06fd06ce06a00672065c06460630061a05ec0588052404f604c804b2049c04860470045a042c03c803640300029c023801d401700141011200e300b4008600580042002c00160000) else (if page < 5 then (0x2c2137b084a6c2119b0038010006102f01700a0020b0038010006102f01600a0020e10308164043c20810308167840c2059028c081840b2051e103081740b30206102e8167840c205f02ce102f81740b3be07f02f813ff817c09e01fdf03f817c0afbe05f02b813ff817c0ae04ffe05f02d813ff817c0b6057be05b02b813f7c0c205f027ff030817c09fbe06102f815ff81840be057c205f02b813ff81840be05be106e81840bbba07d02e8137740ba055026fd02e815409bba07d0308177e81840ba01dc205d0268077e81840ba04dfa06102e8157081740aa04ddd02e816c09bf40ba05b026fd03081740b7840ba05b026d6428b59093d601b007803001640a804800c6c81e40b2019f20590248067c81840b2019c20590248067640f205902af902c8154033640aa04900cf902c8154093e40c205902ae102c8154093b207902c815fc81640ae019b20570248067c81640ae049c205902b8067c81840b2057c205902b8126c815c0aa019f205902b8156c815c0aa049,0xbbe0ba80b920b7c0b180ab40a850a560a2709f809c9099a096b093d090e08e008b108820854082607f807ca079b076d073e071006e206b406850656062705f905ca059c056e0540051204e404b504870459042b041503ff039b036c033e031002e202b302850257022901fb01cd019e01700142011400e600b8008a005c002e0000) else (0xb88586e2157b88556e214fb88536e2149b88506e2135b884bee212db884a6e008003881b80d806802800c2e00f003881b80d806802800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3c4102071028f882040e206df103881b40d30207103781b7c41de071037c081fc0e206fef037813c05ffc0de04f017ef033813c05ffc0de067027f781c40de04fe206f02780bff81c40de02ffe071037813f881bc0ce04f8103e81c40dbda07d03680b7b40fa06d026fd036813405bf40da065016fd036819409bda0710368137881b409a02ded03e81c40dbf40e206d016fd03881b409bc40da065016fd03881b40cbf40da06b016da42b30207903881a6d00e803c01c00d20660320123a40f2069014f481e40d2049f206902480a7a40e2069024f10348124053d207903881a7c81c40d2029f20710348127c81a40ca029f20690328127c81c40d2065f206903380a7c81a40ce049b0853ec214db08526c2141,0xb200b0a0af40ade0ac80ab20a9c0a860a700a5a0a440a2e09ca09660902089e086f0840081107e207b307840755072706f906cb069c066e0640061205e405b505860557052904fb04cd049e04700441041303e503b70389035b0345031602b202830254022601f701c9019a016c013e011000e200b4008600580042002c00160000)))) else (if page < 9 then (if page < 7 then (0x2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3f40fa06d01efd03a817407b0207d02e80f7e81ec0da03dfa07b0368177e81ec0ea05dfa07b03a81b6040fe07d03dfd81f40f603bfb03e81ec0b7f607f03e81eff81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc8586f2155bc853ef214dbc8526f2141bc84d6f2129bc8466f008003c81d80e806802c00e2f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f206902cfc81e40ea059f207502c80e7c81dc0b2039f207703a8166040fe07903bfb81dc0ae037f703f81dc06fee07f03b815ff81dc0ae037fe077033815fdc0f207702bf903b815c06fe40ee06702bff03c81dc06ffc0f207702bff03c81dc0cfe40ee07302bfa81f40ea035fa07502a80d7e81d40ca035f503c81d40abe40ea05501af903a81940abea07d03c81d7e81e40ea035fa07903a8157e81e40ea065fa07503980d7e81e40ea073,0xc860c220bbe0b5a0b2b0afd0ace0aa00a720a440a1609e709b80989095a092c08fe08d008a2088c08760860084a0834081e080807f207dc07c6076206fe069a063605d2056e053f051004e204b404860457042803f903ca039c036e033f031102e302b502870259022b01fc01ce01a001710143011500e600b8008a005c002e0000) else (if page < 8 then (0x16e09904b821f5c13e09904bdb827c1320979f04c825c10faa0b504a8056d412a08500aea82d412a085d504c825402baa0b504c825754132095042da826412a085d504e826412b3a09904a8216020810308106040e2061020c04102079038c081e40e20418103c81c40c30207d0308106040fa071020c081f40e20618082040fa0798103e81e40830207d03c8186040fa079038c081fc0c20418103f81c40830207f03881860208103f81e6040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa0718103f81f40f37f0bcdfc2e37f0b0dfc29f7f0a6dfc2837f097dfc2537e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfe07f02f80fff81ec0de03f8103f81bc07f0207f03b81befa179be85c6fa157be8556fa14dbe8506fa129be02000fa07a03a01b00b803cbe03f010007d03d01d00d805cbe03f010007d03d01d00d803cbe03f010007d03d01d00b803c,0xc290bfa0bcb0b9c0b6d0b3e0b0f0ae00ab10a820a530a2409f509c6099609670937090808d908aa087b084c081c07ed07be078f07600731070206d206a306740645061605e705b805890573055d05470531051b050504ef04d90475041103ad034902e502b602880259022a021401fe01e801d201bc01a60190012c00c800640000) else (0x1da0ad0558237b417a0ad055de82b415608dad055829411bd60af05580aeec15e0ab015f582ec15e0abbb05682ac057d60bb05682aebc15a0ab015dd82bc15a0abb805802a414c0a404400a3a01600a90530290110028e805c02a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41720a9014f482c4152029b9054829c053ce0af053821edc15e0a7043d4829c10e027e7054829c10f6e0a9053809edc1520a7043d782a414e027af054829c10f6e0af054829ef416a0ad052dc82d41520a5e5052821404b6a0a504280979416a0a5042d6829410a025e5056829410b6a0ad0528216a414a085012f282d41520a5b5054829410b5a0a905280979415a0a9052d682a414a085b505682a414bb00b8050026412c0940445c028013209604a0220031b00a004c825812808800c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031720a104c8256e414209904bdc826412e095b905b826412fae0b704b805f5c12e08700bdb825c10e017d705b825c10fae09f04b821edc13e097043eb826412e017b704c825c02fae0b704c825e6412e08700beb826412e087,0xd6d0d3e0d0f0ce00cb10c820c530c240bf50bc60b970b680b120abc0a660a1009ba098b095c092d08fe08cf08a008710842081307e407b507860757072806f906ca069b066c063d060e05df05b005810552052304f404c5046f041903c3036d031702c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 10 then (0xfd05e82ec16b7a0bb05a82b7001720b605a02a0130038f806002e416c0b405400e3e01800b905b02d0130038f805c82d81680a804c00e3e417209901cdc82a4132039f905c82a4133f20c105c8267041720a904cdc82d4132039f905c82d4133f20b905a82a6e416a0a904cfc82e416e039f905c82dc133f20b905b82a6e416e0a904ce082e416e099f905c82dc16b720b705a8266e416e0b5054fc83dc1720b7be05c02dc1640a604b00dbd81700b7059029812c036f605f02e016e0a604b00dbd817c0b7059029812c036bf05b829c06f7e0b7053825fdc16e0b304bfb82dc1660a7f705c82dc14fe80bc05c02d416409401a7a02e016a0b20520250069e80bc05a82c814809401a7a02f01700b505202500697a0b50528256e416a09501ade82e416a035f505e82e416b7a0b905a8256f41720b5052dc82dc16a0b3f305d82dc167e60b505980ceec16a0b3019f982ec16a0b3f305b82d4167760b705a82cef81600af055029811c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bafc15e0a7017f782bc15608fef05782ac14f7e0af055829fb01780b005682a814808cec05802b41540a404600b3b01780b005682a811802cec05e02c015a0a404600b3b417a0ad046f682b414a08d,0xecc0e9d0e6e0e180dc20d6c0d160ce70cb80c890c5a0c2b0bfc0bcd0b9e0b6f0b400b110ae20ab30a840a550a2609f709c80972091c08c608700841081207e307b40785072f06d90683062d05fe05cf05a005710542051304e404b504860457042803f903ca0374031e02c802720243021401e501b60160010a00b4005e002f0000) else (if page < 11 then (0x6f833c19608fdf067832c18fd80dc06803341940c40466e034019a0ca0620230099d80d0066832818808c0267603701a00cd0650230099d80dc068033418808c02676837419a04ded06e833411bba0cd0628237b41ba0cd062e6832c18a04deb0678334197b60cf066832fa01b00d00648318188088d8068032418c0c40440123a01b00d00648318110048e806c03401920c40440123a41920c5024e4831c18a049d906b832418fae0c7043811f9c1ae0c7043eb833c18e087c9063821c08fce0c9063821f5c1920c7023eb832418e087e706b832418f9e0c9063811f3c1920c7043f3833c1920c7d7067832418faa0cd0628117941aa0cd062e4831410a045e5064831410baa0c90628117541920c5042f283541920c5cd064831408b9a0c906282179419a0c9062ea83341920c580030417c0bc05802800810006082f81700b00500102000c105e02e01600a00207f030017e0ba05b02b807dfc0c005f82d815c09e01f7f82fc15e09fbf05b82bc07ffe0bf05d82befc1760b7057e082fc15e03fff06082fc15ffe0c105f82df0417e0b7057e002f41740b40560270079f80c005e82e815809c01e7e82f415a03dfd05e82d407bfa0bd05a82b6f416a0ad04ee082f416a0ad,0xe330e040dd50d7f0d290cd30c7d0c270bf80bc90b9a0b6b0b3c0b0d0ade0a880a3209dc09860957092808f908ca089b086c083d080e07df07b007810752072306f406c5069606670638060905da05ab057c054d051e04ef04c00469041203bb0365030f02e002b102820253022401f501c60197014100eb00bc008d005e002f0000) else (0x3f01c00dd06d033013805cfc06e83681a80cc04e0173f41ba0d5066fe83841ba05de106e83340bbfa0e106e8337841ba0d502ef083741aa09dfd07083741abc20dd06a8337f41c20dd06df083741b60cde106e836c1abf20d90648167e41b20c904cfc83841b2099e106c8324133f20e106c8327e41b20d5064f083641aa099f907083641abf20d906b8167641ae0c904cf083641ae099f907083641afb20d706a8167641ae0d504cfc83641ae0d5de06c035c1a40c604b015bd81bc0d806b834812c056f606f03601ae0c604b015bdc1ae0c704bfb837c1ae097df06b831c12fee0df06b831f5c1a60c704bfb835c1a60c7df06b834c18fe80dc06c03541a40c404a7a03701b00d506903100a9b80d806a834818809402a7a03701b00d506902500a9e80d806a834818809402a7a03701b00d506202500a9ea0d50628157d41aa0c504afa83741aa095dd06a83140abba0d50628257d41ba0d5062fa83541a6095d5069831412bea0d50698317741aa0d3062f9836c1aa0d3f306b83541a7b60d706a834f781a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eef06f833c11fde0cf063823f7c19e0c7047f7837c19e0c7,0xde20d8c0d360d070cd80ca90c7a0c4b0c1c0bed0bbe0b8f0b600b310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f0870081a07c4076e073f071006e106b206830654062505cf0579052304cd0477042103f203c3039403650336030702d802a9027a024b021c01ed01be0168011200bc008d005e002f0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0xf107782bc0dfe20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833fc41de0e7057f883bc1ce0cfff07883bc1cfe20ef07582bfc41de0eb067ff83c41de0ebfd07682b40dbfa0ed07282b7c41da0ad036f883b419a06df1076833415bfa0f107681b7f41e20ed056fe83c41da0cdf1076839415bfa0f10768397b41d60cd036fe83b41d60adf107683ac15be20ed0758337f41e20ed075fc03c01d20e607202a00d1f20e906481a7e41d20c9054f883a41920a9f907883a4193f20e90728327c41d20e5054f883a41ca0c9f9074839c193e20e907382a7c41d20e7064c001c20de06e03601a00a0e106f03701b00d00500182000e106f03601a00a00304001c20dc06c0340140060e106f837414301070837c1bbc20df06e8366020ff070837ff81be0da06b033813c05edf06b833c0bffe0df06b833f841be09f02fff83841be05fff070837c13fc20df067817f841be0cf04fff83841be0cfe106f835c0bfc20df06b827ffc1c20df06bf0837c1ae0cfe106f836c0bffe0e106f836f841be0db067f0837c1b60d78083f41c20dd,0xcb00c810c520c230bf40bc50b960b670b380b090ada0aab0a7c0a4d0a1e09ef09c0099109620933090408d508a608770848081907ea07bb07650736070706d806a9067a064b061c05ed05be058f053804e2048b0434040503d503a60376032002f102c2029302640235020601d701a80179014a011b00ec00bd008e005f00300000) else (if page < 14 then (0x7c83a41720798083e41720798083e41d20798083e41d20b9f907a83a40f3f20f507482e6020f907a81e7e41ee0b903cfc83dc1b2079f907b83a40f3f20f707482e7f81ee0f2073035816c076ff07b835c16ffe0f7079835fe41ee0b703bfc83dc1ae077f907b835c16ff20f707382dfe41ee0e706bff83e41ee077ff07c83dc16ffe0f907b835ffc1f20f7073fc83dc1e6077f907b83cc16ff20f7079835ffc1f20f7079fe03e01ea0f207203500e9f80f507903901a80b403a7e03e01ea0e406a02d00e9ea0e506a82d7f41ea0d503afe83d41aa0b5fd07a83941abf20f506a81d7e41ea0d505afc83d41ca075f907a839416bf20f50728357f41f20f503afe83e41ea0b5fd07c83d41abfa0f907a8397d41e60d505afe83d41e60d5f907a83cc16bf20f50798357f41f20f5079c001e20ee07603a01a00b0f107703b01d00d005801c2000f107703b01a00b00384001e20ee07403401600708003c41d80e806802c00e10107883b4163e20ed07481c7c41da0e9058c041e20ed074f883bc1d20b18083c41de0e98083c41de0edf107783b41d30107f83c41dffc0ef075039819c0ae0377f83bc15e06f,0xd530d240cf40cc40c940c650c360c060bd70ba80b790b4a0af40ac50a960a670a380a0909da09ab097c094d091e08ef08c008910862083307dd07870731070206d306a406750646061705e805b9058a055b052c04fd04ce049f04700441041203e3038c033602df02880231020101d201a301730144011400e400b50085002f0000) else (0xd580ab520a8d480a34e0a6d2829332098cc80632e096ca82532a0148003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e207003781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03501a60d2066032c1948083f81f80f807003001010107883041030107883841030107883841830107c83841030107c83c41030107c83c41830107c83c41c30107e83c41030107e83c41c30107e83e41830107e83e41c30107e83e41e30107f83841830107f83c41830107f83c41c30107f83e41c30107f83e41e30107f83f41c30107f83f41e30007f83e81ec0ee06f02fa000ff07d03d81dc0de03f4001fe0fa07b03b817c07eff07b837c17ffe0f7077837ffc1f60f706fff83ec1ee0ef8003f41f40f407603701790007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41e80ec06e02f00f9fa0dd05e81f7f41da0dd05efe83d41ba07dfd07a83b41bbf60f305d81effc1f60bb03dff83ec1b607bfd07d82ec0f7fa0fb07582eff41f60eb06dfe83ec1e60bbff07e83ec1770007c83d81e80e806c01e2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078,0x1454143e1428141213fc13e613d013ba13a4138e137811800f880d900b980b410b110ae10ab10a810a510a2109f109c1099109610931090108d108a108710841081107e107b1075a070306ac067d064e061f05f00599054204eb0494043d040e03df03b003810352032302f402c5029602670238020901b2015b010400ae00570000))) else (if page < 16 then (0xf106482a40e2049014f7832415206f02480a7341920a90268124053f20c105481e4082029e105b82a40c2037014db82bc15203701780a7c415a0a903880b40539a0ad054813405a029c905682a409202d014da82b415203501680a6cc15a0a901980b4053f20ab05481e4056029f1064829c0e2049013f8832414a0710248097e41c209903c8184033f20c904c81e4092019f906082640f204100cf882a413207101480672415209902480a4033f20c904b81e4092017c9054825c09202900bd582a412a02b014805601080402080ff83fbfa0fcfe81f3f60fafc83e3f2078fb81dbea0f4f881c3de0eef781bbda0ecf08383c2060ef817bba05cec8363ae0d6eb815baa054e9834b9e0cee68333960cae481238e046e28113820c0df80fb7a0bcdc80e36e0b6da82d36a034d982cb5e0aed780bb5a0acd680b3560aa,0x9e4099b0952090908c00877082e07e5079c0753070a06c10678062f05e6059d0554050b04c20479043003e7039e03870370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 17 then (0x5600b0027500930145400a00274609398049806260030013fe04581fbf011607cfc03e002fe0116078f803c002fc0116070f0038002f80116060e0030002f58116056d602b002f50116054d402a002f3809c00bcc026002f2009000bc004581030008000bb601b002ed0116034b401a002eb811602ea804580a2a005000b9804580626003000bfd07c83c40fa079038fe83e419207d03c8127fc1e20c903f81c4093f20f106481e40e2049f707883240ee071024fc83b41920790368127f41c20c903e8184093f20e106481e40c2049f707083240ee061024f883841920710308127c41be0c9038817c093e20dd06481c40ba049e106b83240c2057024f8835419207102a8127c41a60c9038814c093ba0d306481740a6049f906683240f204d024f8833419207102681278419a0c90308134093a60cd064814c09a049f106583240e204b024f6832c19206d0258127f41c20c103e8184083f20e106081e40c2041f107083040e2061020e9832416a05302480d7841820b30308104067fa0f105681f40e202df907882b40f2071016fe83c415207d03880a7e419a0a903c8134053f20c905481e4092029,0xd530d310d0f0ced0cd80cb60c940c720c500c2e0c0c0bea0bc80ba60b840b620b400b1e0afc0ada0ab80a960a740a520a300a0e09ec09ca09a8098609640942092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x5a02a0068028ae05400b8051580a801600a3f814607efc05181f3f00f8023f805181e3e00f0023f005181c3c00e0023e00518183800c0023d6051815b580ac023ce027008f30098023c8024008f00080023b401a008eb814602eae017008eb0058023a805180a2a0050023fe04c01f8031f809803e0063e013007800c7802600e0018e004c0180031ac09802b00635013005400c67026009c018cc04c013003190098024006260086018c004c01000316c09801b0062d013003400c57026005c018ac04c00b00315009801400628c130018980118063f812607efc04981f3f00f8013f804981e3e00f0013f004981c3c00e0013e00498183800c0013d6049815b580ac013d404981533809c013cc026004f20090013c0049810300080013b601b004ed0126034b401a004eb812602e,0x9770948091908ea08c808a6088408620840081e07fc07da07b80796077407520730070e06ec06ca06a8068606640642062005f105c2059305640535050604d704a80479044a042803f903ca039b036c033d030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)))) else (if page < 21 then (if page < 19 then (0xe00600180081ac0c002b01035018005402067030009c040cc0600130081900c00240103f816c07e01b7e02d80f8036f805b01e006dc00b603000db5816c05601b6a02d80a8036ce05b013806d980b602600db2016c04801b5b010c06d800b602000dbf816807e01a7e02d00f8034f805a01e0069c00b403000d35816805601a6a02d00a8034ce05a0138069980b402600d32016804801a5a010c069800b402000d2d816803601a7e02b80f802ef805701e005de00ae03800bb8015c0600176b02b80ac02ed4057015005d9c0ae02700bb3015c04c0176402b809002eae02180bb0015c0400175b02b806c02eb405700d005dfc0ac03f00b3f015807c0167c02b00f002ce00560180059ac0ac02b00b3501580540166702b009c02ccc0560130059900ac02400b2b008602cc005601000596c0ac01b00b2d01580340167f02a00fc028fc05401f0051f00a803c00a3801500600146b02a00ac028ce0540138051980a802600a3001500400145b02a006c028,0xb8c0b5d0b2e0aff0ad00aa10a720a430a1409e509b609870958092908fa08cb08a9087a084b081c07ed07be078f07600731070206d306b106820653062405f505c6059705680539050a04db04ac048a045b042c03fd03ce039f03700341031202e302b4028502560234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 20 then (0x2700b801ee00f003ce009003dc0120078a025002c500a8016500a801650068016a00d002c3801e1400bc00bc58e07c08ddf890c237e8bcf698b27fc0fc03f01f3f81f007e03c7e03e00f8078fc07801f00e1fc0e003f0183f01c007c0307c03800f0060fe06b01f80adf80d603e015be01ac07802b7003580c0056fe06a01f80a9f80d403e0153801a806002a7e03380f804ef806701e009de00ce038013b8019c0600276b03380ac04ed4067015009dfc0cc03f0133f019807c0267c03300f004cf006601c0099c00cc0300133581980560266a03300a804cce0660138099fc0c803f0123f019007c0247803200e0048d60640158091a80c802a01233819004e024660320098048fc03e010fe00f0043f0038010f800c0043d602b010f3809c043cc026010f20090043fe06001f8081f80c003e0103e01800780207803000e0040,0xa0a09ea09cb09ab098c096b094a092a090a08eb08d608c108b108990881086908510839080a07db07ac077d074e071f06f006c1069206630634060505d605a705780549051a04eb04bc048d045e042f040003d103a203730344031502e602b702880259022a01fb01cc01aa0188016601440122010000de00bc008d005e002f0000) else (0x6202d014f101880be080c405f880bc053880bc05b84082021c202100cc101080670808403b0404201d8403a0198202100fc201f00cdf00f803ff00f803fd00e8036e807402b7404201df404201d8403a015db02ddd80ee7c03f3a01db603bb601fec03f6c03bd8076c406342021a2031a2021c404344013880261004d1006e200d8401ba009a200fc401f0803fc013e00d8f007cf017803e7807c01f3c01e007bc01e007f803c00f1a00d9a02d006cd00e80366803400b6803400b24012005a4012005c802400b4802400f9004801e3809c00f1c02e007,0x6b70697067606550635061505f405d305b2059105700550052f050f04ee04ce04ae048d046c044c042c0417040203ed03d803c403b0039d038903760361034c03380324031102fd02ea02d702c302b0029d028c02780265025202410230021b01fa01d901b801980179016401430122010100e100c000a000810061004200210000))) else (if page < 22 then (0x15e08f043cf823c10f9a0ad046e6827411b5a09d046e6823410b5a08d042ce823410b920a9044e4826411392089042d4822410f32089043e3829c10f8e097043d3825c10f8e08f043cb823c10f8a0a5042e2825410b4a095042e2823410b2a08d042d1821e4c10f16087a3042c982162c10b0e085f6073029f503980cfd81ac097bc0d602bde06b025fb03681afb819c08fa40ce027ca045012f503281176819408ba40ca025da069032f981cfac0d7ce067f605b025f1030814788144093c40a204dc2051026d102681278814409f840a204fa204f024d10278137d80ec057ec076033fc076033fc07a03be2041018f101880a6080c40530406202d,0x7dd07bb0799077707550733071106ef06cd06ab0689066706450623060105df05bd059b057905570535051304f104cf04ba04a50490047b04660451043c041b03fa03d903b80397037603550334031302f202d102b0028f027a02650250022f020e01ed01cc01ab018a016901480127010600e500c400a400840063004200210000) else (if page < 23 then (0xe7072fd836c197f60db069ed834c197f60df06def836c197be0db069ee836c1a7be0dd06df883841a3e20d1064f08344193c20d1066f8834419fc20d1067fd82ec157f60bb059f88304163e20b1054e082c4153e20b1056d882b4153e20b1057d882bc15bc20c1050f08284133820a104cf0828413b4209d04cf0828413f4209f04cef82fc13fbe09f047ef827c12f7e09f04bee82f413bba09d046ee827412bb40ba04f027012408adb05ddd822f6c13f7609f9f049ed8276ec13b3a08b9d049cf8277401600a00470230111a20b1d1050d88286c4113a208db1046d082374411f6208fa1047c782373c15e08faf04f823f3c11e087,0x7b0079b077907570735071306f106cf06ad068b066906470625060305e105bf059d057b05590537051504f304d104af048d046b04490427040503e303c1039f037d035b0339031702f502d302b102680253023e0229021401ff01ea01d501c001ab0196014d01380123010e00f900e400cf00ba00a50090007b0066004400220000) else (0x2980cc05401b00b805002200a00199c0c003881bc08002fe806c034019208f044021c091f00e004001e40ec06803081780b005001c00826a0d403a01700b00550220053f819c08003f81d80dc05e028013c08c03e0077403601aa0cd0648220091700b505682a414c0880145801c007f03c81840bc0580280082c41520400177083701b00d005002040f2071f105c02a414c08803480a3c41ce0b80548298110028ff07e83ec1cc0e4043ff82e016e0b2053025806d5008604200a26010c08400c5b0218108036ec06e03401880c00460130081f40be05e02ec1640aaff07883b01d00d005801c3f41e20ee07403401600709402a00d003801a80c0052005a703380dc05e02e814009e04d00700362e05a01d00780380120056f83701b00d706a831c1880b502a6e03601aa0d206202d40a9b00b7050026412808800c7c835414609901a6c035c16e0a905002640317007802000fe071034013c0617007802000fa07103401340610007883b01a00b003c81a40534105401a00700300148090011e60d3059fb83cc167ee0f3069fd83dc1e7ea0f3059fb83d41e7d60cb055fd83ac157de0eb055f683ac157da0eb065fd83b41d7de0ed075f3831c14fee0e7053fb839c18fde0e7063fb83bc1cfd20e7053f4839c18fee0e9073fa839418bda0e5052f6839418bea0ed072fa83a41cbda0e9072f983afcc1cbd60e5,0xfda0f690f200ebd0e260dc20d2b0cd50c7f0c0e0bdf0b7c0b260ad00a870a310a0209d309a4094108f808a2084c07e8076a071306a3064d05f705bb05650501049d043903d503b30391036f034d032b030902e702c502a30281025f023d021b01f901d701b501930171014f012d010b00e900c700a500830061003f002a00150000)))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then (0x3b01760b0056829011802c8003fc1c20dc068027c0c10007e83e81d80dc05a81f3d81800be059029812c04001b46013006102b80e006e0190047f83f41f20e806b83540f13405a01f40f203c01a80a4048014bc03e010007903401600aa035014c001fa0f907983b01b80db03e5c01e007f03881b00d00500186c03541700a004c822010a018b404201d008803c01c009002800c004fe07d03d81980c804201100780380120057203501980c805a02100e804401e00e004801540060020008203e01e00e2fc0f1077837c15e08003f81d80bc03eff07883841b00d70500183a01b00d70678324110048e405a02b014a0a204200d405bfe0fd07c83d81d00d806a81e3e015008003c81d00d005801c00c00520260047c83a01aa0cd06482200910007083781a00c905002640c1fe0f106082f81700a00207e83d01b00d506683241280548003841bc0d806a834019a0a0d0058028011c088006dbe2c9827813801e00e4a40a003001000380180088003841bc0d906a8340140060da06082f415a09e049022ad015007403400f007003501800a40480140046b0218108056ae043021005d9c086042013b8010c0840307883941700b50548220051fe0d806b834818c09602b4001f20e806a83241700b503c4001aa0c905002600c005d00c53019807d03881700a004d0220033e01a808003c81d80e806802e01600aa04400a6a02d01380950420052000fd07d03d01e20d506681f2c20c0040010407c0380180082800c004001fc08203801b80c0041a808604201533010c0840267f037c1800bf05d02d807d6808604200d2a80d406001e40b8058022010006a014bf03f81c008003b01c40c005702780fb4019a0ad054828011c088fd07883841b00d505001832418e08702b013b0010c08402056021810802ce805c02d415a0a904400a3ec1be0ba04f027012408afd07c83d01e20d806482e00f14105701b807c030017809801d4104e017007802000e8050019f20c906082c01520a604400a3a01aa0d00648318110048,0x172a16d4167d162615c3155f15091498142713c3135f12fc128011f71161110a108c10360fe00f7d0f1a0e830e2d0dc90d730d100cac0c630c170bc00b5c0b060a6f0a400a1109e209b3095d090708a3083f07ce073706ee068a062605b505860557050104d2045403d60380032a02ee02bf0290023a01e40181011d00b900560000) else (if page < 26 then (0x5a42bef6b07c01e2b402181080060025801c007f03c81840ae0500107f83f41c20db06802800c15606b01d80bc05802b811806e019a48140060020007003001141028013c06002f01000300114102800c004000e0060022980f107682b40d805c028013408800cfe06702000fe07602f014009e04601f00bf841ae0be05b828013e08e00f6c035c1aa0b705a8264110018a0030010007f02080e005e020d505e02ec1700b705a8290069b00d505c02d414009904b0223c41920b80548298051fa0f405d82e016e0b504a00d2000ff07e83d01d80bb05681f2580ac03e81340780300168092ec16e0b005782b414c08e01750018008002080e006a02d0107202d01500a5051021006a0299483300d805c028013408800cf907883841b80d806802800c1fe0f106082dc1320409402a00e204901c00a4049fe0f907403841b00b805b81e29c0ce03701780a004f0230086500a803400e006a02d0148023f01d80c005a02c015a0a404e023007802c8003c41d80e806802b40e10007f83c41d00d005781c2820a803400e006e02f0148023f607f03efe02d010007d03a01b00b803c01c00d4048014ec06e03341940c40267302d81500a7051021806e029a603300d805f02e014009e04d0078032e20fc04001f40e806c02e00f3e41e20d8068032418c0c404cc641c008003081700b005001050018007d02080f80700300105381de0ce02f014009e046017803af00f803e81e40ec06802c00e25c0ae038813c07c02f01350018008003e810407002d0104a015006801c00dc05e0290046d030417e0af04e02481154107802000fe071034013c0610007083781b80d80307c83c41d80e105481c3e41e20ec07082c0152070a0030010007f02080f00700378c038414205801c0064028008ff070830417c0b80580280081ba0d50308176f00f804001fc0f206802b81240712907802000e206c03401400614806401a00b005502681240114e06701dc0dc057028013c02e00e97043806402f928c420ba01d7402c01520a404400bc04e007,0x174f1737171216d3166f161915a8155114ed14961418138e132b12c812641201119e115510f2108e102a0fc70f630f000e9c0e390df00d990d360cd20c6e0be40b8d0b360ad20aaf0a1809cf096c08ee088a082707c3075f06ee068a063305cf056b051504b10467041e03c803640300029d026e01fd0199013500c4009500630000) else (0x2ae086023009802c00e004001ee2086023009802c00e004001e92086023009802c00e004001e52086023009802c00e004001ec2086023009802c00e004001e6e086023009802c00e004001e9a086023009802c00e004001ef2086023009802c00e004001eaa086023009802c00e004001e32086023009802c00e004001e82086023009802c00e004001ee2084022009002800c00400166a084022009002800c00400165a084022009002800c004001652084022009002800c0040016c2084022009002800c00400169e084022009002800c00400169a084022009002800c0040016aa084022009002800c0040016fe084022009002800c004001682084022009002800c0040016ca024811408604200480140060025942b4826012401800957c049022802400ab24569049004ab4022810800a0025680450218014006e860f203970307503981c806a0330193a11c5c1d40e6035019b1117e415c02ec205fb05700bae8169414409e011007af416fc144022bcc5bd051008ae8169c144022b785a704f007ade164c13801cb4c57d04e0072c915f4130018c9862305d00eb24187c17403ad8a0da06b01680adbb8d8a0da02d6c706d016b4f833809d9dc19804cd3867306401237783800c1dac1f807cddc6c7d8c69fd8869dd3c677d38675c98625c94623c90621c445fbc405f9c3c5f7c205e9bf05d1bec5cf,0xfca0f660f020e9e0e3a0dd60d720d0e0caa0c460be20b7e0b1a0ab60a5209ee098a092608c2085e07fa0796072306d706980666062705e805c3056a051e04ec04ba046e043c040a03d803a603740342031002de02ac026d023b021601f101cc019a0175015001380120010800f000d800c000a80090007800600048003000180000))) else (if page < 28 then (0x1c20d506082d413a08cfe07c03981bc0d806b831816c09603b015af00f804001e40e806802b80e36817e0b304f027012408ae106a82f016a0a004e8233701780a004e82501197807c01fc0fa079034015c0ab7807c02000f207603a01a00333405a01f40f203c01a80b4052014a6037419807d036014009a044016f0836c1b00d706a83401400609702b80fe07101b80bc05200eb7857d04f0270042019d6067031c13004700c4a015006801c00dc060029003ef02f814009f04b023af80fc04001fc0fa07403881ac0b9ec0be05d82dc1560a604b00db4f83680b57e07f02000fe07d03b01b80d603ea6033011a06c02e014009a044b8821808c02f014805800fae0c905c028013208804380635c1920b70530238110087b803c010007f03881a00a002f8c02600b003800c8058029ae0c905b82bc152087d7063029813e088043801bf41e80d806a831013a08502a5c410804401a80a402800c00400166c0b603f81d807003701780a402db00d706783241880880246c02e016e0a004c822010e018c906302bc152096043ec035419a0c90630220091aa0c905a8290118088042de01f008003f81e40d005801b8066000fd07c83a01aa0b804c81e2000fd07d03e41b80bb05a81f2980fd07083740d805002681100190007f83e81f20ee05f02dc0fd5407e83e41ea0d402e01600aa04400a4001c20dc068032414009903053019806c02e014009a044016ca015006802080dc05e0290044b8210030017fc04302100f9fc08604201faa414e084013cc825c108017f107481a6b207203501980c804201147016809c03a0170078038012007802800d6902d00e803c01c009002aa605a01d00780380120054cc0b403a00f007002400a95816807401e00e004801569021008802400a0030012f20e603b01b80d0067023009a100a00440180090040014007003001000596814006002000700300112f02800c004000e0060022c2050018008001c00c0045340a00300100038018008,0x16ad166415da1576152014ca1481141d13b9134812d71274121011c4117b111710ce105d0ffa0fd50f640f000ea90e460df00d8c0d350cec0c960c330bc20b510afb0a980a4f09f909a3093208ce086a07f90795071706b3064f05eb05bc058d055e052f050004de048703fd03a6034f02f802a1024a01e6015c010500ae00570000) else (if page < 29 then (0xad008a00c80280130007883b81d80e803870833c16009f0460222c00e004001f40c205802a8140041d20a903881a7a81740af05602ac14408a017e783241600af05002301117e07f02000fe07a037015c07d4c06601f40d80550280134018005b882700fa04d01e008003a014bf03f80fe07d03b01b80bc03ef405e02e016a0b204280d35c1920b7057822010f5a011400a0030013e81dc0ec07583281552c05601c409a03c01800b40490006082f01600af056829014008f0460100059ba0da05e82e813c0920454001c20d806b833c140060d8c677a703380dc05e028013c04e007fc07c03901a80bc05c02d414809403e81540691804c016007001900b003c0117e07f02000fe07102f015c06e02ff807802000f207403881b00d005702800e0061aa0c90588290132085be03f010007f03e81b00b803b016df01f808003f81f40e606c02e01576016e0a9050026410e018ed06002b40e206d0207083401600ad04e8238111aa0c90520264118088042ff03b81800b605802bc14c09e04701fc06e02ef6070836c1b00d706a82580ad4c06601c40b8050026811005be80dc06c03541920b50428153701780b5050027410b28056829410a06801c00c0052008b805802a414c08801680a004a005bf03f810007f03e81d80dc03b017fe03301300710368063401920b0056828011c085b605401fc0ec06801c00dc05e02900b0022b815007f03701a007003701800bc05200e0045e02c015a0a404601f40da04dd980dc06bc20d8068030417a0b9056824811e08a0305f81fc0df04001fc0ec04f01b80be9c0ce03f81780a004f02300be000fd070836c1b00d703070837c19e0ba04e0248115a00cd06482c014008e042c6013007902a80e004001900a0023841be07f02fdf81fc0ef04001fc0ec05e01b80befc0fe04001fc0ec05e02780dc05f79042011005a02900a002000bc80ac054029410e02d014d3819c07f028013c0940460076a832416a0ad0440216e00f004001f40e206802800b7f81be0da06b023c10e05eee070835c1a00cf063023809d2c05601c40d803c01a80b405200c,0x180817c9177f173616c51696163315dd1579150814a4144013ea13a11362131912b5121d11c71170115810f4105d0ff90f880ef10ea80e370dc60d700d270cd10c7b0be40b810b1d0aba0a710a000990091f08d6088007f6075f06fc06d9064f05de057a052304cd0477040603d7036602f50291023b01d7018e012a00d400710000) else (0x7f83c41d00c105802bc15a07002000bb8019008003f81a00c2058028013c0920460100022f007f03e81e40ec06802c00e006b0007e83e81d80d505e01f3c41dc0e806802c015e0ad053029411c0700177983701b00d506202500a9e20b80548298110069018ff83c41820b80578280081e20b80548290110069018c6410c04601b80bc02c00e004001ff41e20e807082c015a070b705a82b41520a604400a35c16e0af053022010e047c405682a4128088042ff03380fe07d03b01b80ae050027811808203e0077f03380fe07d03b01b80bc050027811808203e0074001f20f307403601ae0d503c4001f20f607983a01b00d503c5a02100e804401e00e006a02400a0030010005b604301fc0f204602080e006e02600b0038010007a482600b0038010006402c008b260cc0264a016e0af05381a00700300148022a010806802200e00600290120050018008002db02180ec04601f00e006e02600b00380100078003fc1820bc0578280081820be05b82d415a0a00207d03d81e80f306902cafc0fe04001fc0ec06e02d80fa000ff07883a01a00b0037813c05f7807c01e40ec07403881600aa03801a8066e00f003e81c40dc068010eb03380ec06e02f01600ae04f023008402df00f004001e40ec07103701a00b005001c00c2000e106c03401820b8058028012408a0300102580ac03e81c407803501680a40195507c02000f207603a01600715a02500a804501a007003001780b405200a0047f03e01be08003f81e40e805802780e006e02fee070835c1a00cf06302bc09d0006082dc15e0a004c8102e00f003f81f40e205001780b6e00f003f81e40e204f01800a6c208602b811806e029007001f25164c14402200eff83981c20df063821404401de606f831c12e08f042811b8419e0b004c8238118088f106482e01520a404400a3e41e20d80648310110048a403200d005802b8140092007b801fc0fa07103701a00a0030016f7036c1a00cf063023809dd80db068033418808c0264a015006801a80c00520260045f01f808003f81f40e606c01e00d6500a803400dc06a02f0148022b4022809200a004d48224031fe0fd070837c1ba0ba049022a000f907083701a00990304001b40c105e02bc14009c0490228081dc0de06b834019e08702756804500a4014009,0x1a3b19be191a18a9185217bb1765170f16b9166315f2159c154614f014a71403135f12fb12971200115c10f810d310620fcb0f340edd0e870e3e0dda0d690cde0c870bfd0b660ace0a5d09f9095f08c80865080e07aa074606e206a3064005ea0594053e04e80484041303bd036703030292022e01ef01cd016a01130095003f0000)))) else (if page < 33 then (if page < 31 then (0x3e41600a90530290110028b003841be08003081700b00500107e82ec1600af056829011802cf607983781b00d706a83180ad9008403401600aa04901a80c4048005da05d02841320920457f82c015e0aa053023805d40060020008203b01c00dc06b928b4a0a204e80e804401eff07882dc1600af053023805d88c1b40c005d0102ec1700b50558290128034c005b82bc14809902000a3e41e80f107083601920b803c708324132094044015c06e017db06b833c19a08e043813a580ac03e81c406002d0120077141680ac0528288049c20d704c825011008700c4001fa0f4076037017607ce806c03401920c60440116000fd07a03c41b80bb05681f3a016e0b00548290110028d706782dc152088043e7032418a08602a013b341920c504301524c0a603300d805c0270035e01f008003f81e40ce05801c00a6020fd07882600c2018a403200f207102c01400920460047402c013007902080e4050018f606f035c1aa0c604b015bc41ae0cf057817c08fe20cf05f02bc14c02eee068033c18c08e03f81840bf2807883a419203801800a404c008e00600260043e20d8064831015208802470307801c310148094046022010bac0b604b824811e0168c811006a02900a0030010005d605b029c13c097049015c06f9c0ae03701780a004f02300f806002f0137002881080600210088024004ff07c83c41ae0c905c01e3741a80b404a8248108014a003000fe07102080e006e03001050018007d02080dc06002f0100066e01600a905202200f2069024c001e20eb06802c00f2069014d0409e04901800bc04000c0045040e204f01800bc04000c004500180079030810407c0380184001fe0e106c034017409e04902341140608003841bc0d806a834017409e04902280c15a02500a805282280d003801b80c005200aff07e83ec13c09c049022a000f907883941a00b005681c2f20f1077833815e05e028013c08c00ec505a02a014a0a201a80a75c1aa0a004c825011008700c7f83c41820b005782b411a07002000ba000f107702c015e0ad05302340e002e,0x17aa175416e31680161d15a015571501149d144413e113a2134c12f61293123011da1176112d10d71080102a0fc60f700f270ede0ea20e4b0dda0d900d1f0cbc0c660c1d0bd40b710b000ad10a7b0a560a0d09c4096008fd0873081007ba076406f30682061f05bb055704f3048f0404037902ec0296023201b4015e00fb007e0000) else (if page < 32 then (0x1fc0df06d035819c0bf02f7602f015a0aa05200b2500a805181a006e03501800a6ca828c03d7007802000e206e028012406002994814009e0300178080018008f907883a40b00500248118070030014809801146040a304f024811408604200480140060024d016807d03a00e006a02d0148052500a801c00d405a0290130023300d805c02801340880300100038018008ce04301b80bc050027811804c016004001e000f907b03a01b00d506983140f16007002000fe06102c013c0412c05601f40d803501680a40192805401e40d00300148090032008ff07883b01a00b003c81a40534c07403601aa0cc06482340d805c0280134091c20dd03e8177601aa0a004c825811001800afc02a00fa07903b01a00b003701780a40113605b00ec07003701a80bc04c016f9078830417c0990207c83c41820bc04c8102000f107703401600a303e81b6500a803c81a006e02f0148023d01b60d806a83101280549402d815c0a804302100d00350148022000e106f03701aa0d00500267a01ae0cf064826409141030815c07c03700f803bf81fa0f807083781b00d00600280100060fe06002fc17a0ae04f00fafc0fe04001fc0fa07302f00f806ff20d7051826406df20a303081640920348003841bc0d706802640c1f20e806b833c1920880244001c20dc06c0340182060b002000fa06102f01600aa0500104601c20d906b826007002000c80580117807c02000f207603081240700299703fc1e20ef051821810803e01b80c00536007002000fe06102e013c0410007883a019e0b005781c3fc1fa0f106782c015a070f1077830015007e018d301e20ed056817009a044018ff03f018008103f0186000f107403341600ad03850018007f03e810407803801bf783b01600af056829c14808c0167083341600ad0500238111d00d806483100ae047003fe035010007d03a01b00b805802a8110078014d406601d00d805c02c01540a004d0220050019f80ed064831410a08003e81d00aa03c018fe033010007d03a01b00b8050026811007800cf906b82e014009904400dc02e007eb06582c015e0a604700ba000f907b03d01b00a903c4001fe0fa07b037815e07ebc05802bc15a0a7052023c11802c,0x194918f318aa1846182117b0174c16b516a0162315b2154e14c4143a13c9136513011290122d119511661103107910080fbf0f760f120eae0e580dda0d760d2d0cd60c4c0bf60b850b490b000aa90a5309fc098b090d089c081107ad0756070006b70653060a05b3054f04df04890433039c0305027b01e40174011e00c700700000) else (0x7f03901bc0c804f021008802400a00300129a0ac03600f006002d0120032000e106a83341320608003fc1c20d706482800c11906401600a004902301100110006082d41600ad04c8103fc1e20c105a82c015e0a00206a02100e805c02c015408802400a0030010005ddc57d06d028813c09c04902280b402200f007002400ac9457d05d028807402200f0072e71697d20f1f683f7c41b00c906302a4110048f107403601920c60440123c41a00cd056828011c088fe05682940fc029012c2014008802f0168090040014007002000b28054010406e02f01480900112805401e40920410148090011e20ee074033415a070ad00f8054022810007903a01a00b003801b80b405200a0046701c40bc050027811806002f01000300116007002000c205c02c00c7c41d60bc05802bc15a0a401676a381d201ae0c704381a00a00490220022900c8034016009e049003ff03c41de0eb03f003e000ff07e83841b00d005d027010a060fd06c03541a40c404a0153fc1e60e106c035c1a409602b5c40a004d01680a404000e00446013006102a80d40520190047c83c41dc0ec06802c00e10007e83d01d80dc06d02d413c09204501f3000800060027c83c41c20d506682800c19c06e02f014009e046018008001c00c00453819c07f030814009e046017e002a414a0400160097f41e20ec0740384160070ec07403001600af04081e40e00408083fc0e006002070828c0b32807882c414603701a80a68c0c0059a703380fe06e02b813c09200ea8043021008203901ad0018008003e810407c03701adb02a00fe07903400e006e02f01480580114008082f410007d02080e0060020fd07c83841bc0d806a8183e41920a3018e002000a004101e00e00600200070030011fa0da05e82b413c09204578828c0134e06701b80bc057027812401dfc0c004001fc0ec06e02f010407c0380180082920f804001e40ec06802c00e2c00e004001840bc0490100067c414603d01afe83c41c20d804e8183e41b00d00648318152048,0x1713168a162615dc1585152114ca146713d0131c12b6129e12881272121c11c611701127109d10390fd50f8c0ecb0e410dea0d870d6f0cfe0ca70c5e0be00b8a0b270ac30a5f0a09097e094f08f9086f080b07c2076c06fc06bf069d0646062405c0057705130489041803c20393030902b30291022d0196013200ce009f00560000))) else (if page < 34 then (0xb2a0a2021008b981ac0ce0638218108057e606b033818e0980430063f81f00f005801a00c00500240103e01cc0d6067031c10c078c90510248114089cec64d021674325810b391924085d00b805802a414c0a40510248115520a20490228113e40ea0730390145440920450218109cc0d6067031c10c046e606b032018e0860237203301900c50420113a01ae0d5068033c1920a2049022810bae0c8054822010e04e02400da500a803400e005e029003f4035c1a00c906082e016e09904402140914803c81600ae055028013c0920290040017a01c00d706a83401440870300122b015006c03400f007002d0148090018008f607703a01ce0c605374035c1aa0d0064828812408a0428123a01c00d5068033c1440870300123a01ae0d5068032411008502464d06b015bc41d00d5064826411008502454829c10e0360177403541a00c904c822010a048f106f032015e08702b013809188c1b40ba03f81f40f6042bc03e010007d03c81940b0038014e803041600a204c824811c08c0455e01f008003f81f40f207302c00e35419a0a404a022010be20ee074034016007d03680b65c0ad05581b807c030017809801d7e07f01fc0fa079033817807c02fdb06b834019e0c60470138097d80d5068033419408c02677035c1a00a804381fc0c205f0146d83541a00cf066831011804c9602b00fa03001680a804800c9602b00fa03b01800bc05a0240066ee2be82880fe07d03d810804401e00e7402e016e0b505802a41440920450220051d00d505402640980480147883b81d00a80380130058028a0030008203e01c00d405a020ff07882ec1600af053023805d7004001c40dc06c0340086000f907403841ae0b805b81e2f00f804001fc0f207402c00dc0330007c83c41c20df06c035c15209903c0063fc1dc0bb05802bc15a08e0175f81fc08003f81b80bc05702080de000ff07883b01d00cf0587f83c41c20d704c8183811b141b405ae106a82d415209900c70832417009904b0063fc1be0cf05d027012408a,0x172016ee1698164215d2157c1540151b14f614d11461142513e913ad1364131b12d2125511f2119b1111108610160f8c0f430ec60e560df30dce0d6b0d2f0ccc0c690c100b9f0b2f0abe0a750a1209a1093008cd0877080707a4074006cf064f05c5056f050c04a8044503ee038a0319028e022b01ba0163011a00e8009f00560000) else (if page < 35 then (0x1ae0c9050026412808700c7c03601800b4054028013209404400e0031580a803601a008203801a80b405200c0045602a00d806801e00e006a02d01480300112e05701c409e04101b80bc053a80b404e0254108035002f202d01500a5051021006a005ff07e83ec1e20e9064828b6014009904982200313008700c001311836817405a02100eb128368174042e605b02b81500a705102100510007f83f41f40f107783b01b60d505101f3a819c0cc065822809e04d8003fc1fa0f107783b01c80dc06a82880f9fa0f106002a0146080034018407003501800a40410007f83e81dc0d705f01fbf41e20ed060021810808002680e006a0290106002b010006c026810407003501680a4041c08ad20a20490108044012fd07d83a81cc0e406d828bfc1fa0fa07883901aa0cd05802880f8070d706a82e0140099043806300158080036010407003501680a404000ccc04381300094006002d815c0ac040010407003501800837715f414405a021010407a035011007b00100079024810407003701780a4048020c005602000d804101c00d405a020002e002a010006802080e006a02d01480800110007f83f41e20e806783341617004001c40d806802800c005e02b007cd016804101d80e006e03501200537715f414406102e813408403a01100780398c0af0548258110087ff07883bc1d00d706a832418c0a204c8258110056c005602000e204d02080e006a02d0100016e816c0b4059821c06e035c0040013c09204101c00dc05e0200060023f41e40f10768398145fe0f106b834019e0870277f83cc1ae0d5063026412c056d7060028011008702000d4030015ff07e83c41d00cf05801c37715f414405a02100e804401e00e4001fe0f207883a01cc0e405682880e1648afa0d706a82881400990490228082039014f4035c1aa0cd064828812408a043d1026412408a044f402e01600af05682a414409204500a3901a80cc062815400b5a01cc0d806b03541a00ce06482281100570278120014004f907b83bc1d40e405b828bfc1e40f10778390145f20f207883a81d20a28003f41e20ec07203701a00bc05802880f8070ff07c83dc1d40e405175036819c0cb045016c09ffe0fd07d83981c80a2ff07d83981c80db0516d03381980cb045013c09bd40da066032c11405b026eee2c98288084022,0x1a851a2f19a5191b1891182d17d71774171e16d516a6165a162815c5153a14e4145913b5135e12c7123d11e4118e110410ae10240ff50f6a0eea0e600de30d590cf50c770c060b790b300a8c0a0209ac092208d90883082007b0075a06e7066905cf055f052304a6045d039c034602fd02b4021c01d3017d013400eb0095003f0000) else (0x5680a4032011406802c014009e04d024802b841aa0b804c8214031fe0c005b82c015208e03881bc09e040800384180099030012408e040003e002100800048003fc1c20d706802640c15606b01e40bc05802b811806e0078003fc1f40f605f01f80be057027cb015806c026810406a02d014f882c405c02cff07e83c41dc0d005681c2000fd07d03d01b80bf05d81f3fc1e20ef06b033818e0860234001fa0e106a8340132060fd07883b41c00a8034018008203801a80a4010005fd07883841aa0990304a418004101e00e006e03001780833010804c0025402100500048003841a80d0064826412c09204402100c003500c0052500b605702b015006801c00d4052008bc82d00e803c01c00d40480148003fc1fa0f306e035417807ca204c024811408600c001bf41e20e807082c00e006db260da05d028813c09c021008b26164c1740a204f0270045e20b805a02c01580a9053028811008401a80b4051fc08403f0012601080180026201b40a8045016007001a00a0027602f015a0a904280b2900f006b03200e006802c0140092007ddc57d05101840be04f02100e804401cf406e03541920990428153681a00ba058026411c08c042e002000a004d02080e006a02d01000380112805402600d004101b806000fb80d8062030013208503c81d4080035f207303901960b0057829814408e0174a01800a803c81a0080035017801fb817c0af056829811c02eff06d02fc16e09c042dc02b41520a60440214051aa0c905b828013208500c6b835414009904b02140312805b02b015006801c00d405e0290047802140e00068003fc1f40db06b82f816e07ed705c02801320940440062580ac036013407803501680a75c1aa0a004f826412808800c708324160099045822218108013ec06e035419a0c90460133601aa0b5054826412c08800c50410804401a80b4028008002d040a0030010002c0112806b02b015006802b00e006a008fd07a83a81cc0d50515c01e008003881a00a004f017cb015807102680f006a02d014cb015806b01e00c005a0240067802a0100071034014009a03801a80b4052008,0x183b17ae176516e81677164815f11580150f14ab147c142613c2135f13081264121b11aa117b114c109a101c0fb80f540efe0ea80e420de90d450d160ce70c770c2e0bb00b300ada0a7709ed0989090c088f081e07c8077f072906d3067d05ff05d0056c051604b2044f040603e4038e032b02c7027d020c01c3015f00fb00970000))))) else (if page < 42 then (if page < 39 then (if page < 37 then (0x12805702b015006801c00d4060029003f403601ae0d0064828013209604402140900189402d815c0a803400e0060029003eb02d813c097042815e000ff07083701ae0c90307f83201760b005682a411c08702400bbfc1e20e807082bc0e10007e83841a80c904c821c10806002400d4031b00d406803301920c60440210091c80d4066031410980084040011008203c01c00c004802000a00300100058003f41f40f107003540c004101e80d78015c060027803fa01aa0d006482e01400990438120031ce0d806803241520880438123941b00d506803241520880244b015807d02680d406002d002f402c015209904b82541100870146002b01500800388134070035014008000bf00e806002d01600a9052026011003801470303901a80cc064e060e403901a80cc0649401a00700300148098048005d805c026412608800c6c028813208f0440218108018f607983781ae0d504c82580adfa0da05e82b4142099049022ba016e0b0054826411008701474035419208f044021c0914e06701c80dc06603201780a004f026811807401c002d3019805c02d814009e04d0220033a01800b0054826411008402000d8051d00d5067832411008702474032413208402a0130090004d5066026412a08403e81700a004d02200d405a008002ca01980a804381a009803801af4832414c0a004f826412808804380635816c0ae02b00a404f920c7060021c09c040cc056003400bae0d006483101320870247302d815c0a805382881080298003f41f40f406a833015808d04502100f9800ac04c02000d804101c00d4040018002f4035419a0c904c8123001580a804001b008203801a80a0040005f106002b410007403881040700350168080028005c806002b010006c02401040700350100017901a80cc06282100aa04de806b834019209904381235010807402e01600aa04d0148090028005c804201200099e0cd05682a414008e0445001800a104001040780380184001fe0f107603ac1d00d005850018008002080f0070009e807302c015c0a9052022010a028003ca01c00a8034018008203801a8016980cc03601700a004d0248017e81ec0f4079836c1aa0b29602b00fa04d02080d405a024cc04201f40b8050026811006a02d00a002000b0007f83f41e20eb07401c3b81760b0057829811c02e,0x1a851a07197018ff18b6185f17e2179917011691165515a4152614ea146d140a13a7134312d3124911bf1180113410d0108710240fc10f5e0efb0ea50df30d820d050caf0c4c0b9b0b370aba0a710a2809f909a3094008b5082b07e2075806b4062a05d4057e04f404c5046f040b03a7035002d3026201fe01a8014400ad00560000) else (if page < 38 then (0xf106c03401920c404401e40d2029ef074037c1b40d806b03401920b0050027811008503f817b841be0da06482c013e09904280633015806c02e014009a04402080d405a0290067883841ac0c9054826410a071014ff83f41c20d506802640c1fa0da06002a413c08503881b409a040fd07c03841bc0d806803001400800307c035815008003c81d80e806802f01600ae03801800a400fc20df06b0324132094042815c0310007e83841ac0d5064826410a05700c7403841aa0c904c82140c2055d8068032418808803c81c40d32c07002b00d8060026810406a029d506482e01400990428062000ff07883b01a00af03850018008003f810407603801a80c3c41aa0c9054026410a07903480a76018a0a004c825811008501b805c00fe20e106b832416e0a904c82165e0c0040010407c03c01c7e83c418009903001500817f060020008203e01e00e29c0ce05b02b80fe061028011806dfa0f1074038415a0708003f41c20d706a834019209904281840a929060020008203c01c00c0041d00d806b8340192088034811ff41d00d706a83401920a004c82140a8018bf03f810007f03c81b80bc04101bea832416e0990428104043c008604001fc0c2058027811804c02000b0038010007fd078837019a0c90428132000ff07e83c81e20e607203401600a20387c02a010007f03c81a00b003801b80c0052007a0030015c0ac04001fc08203801a8082d0150074034010407003501800b40520140047883601920a904402140aa04d022ff82fc08203ffd07882f015a0a404600b3a01ae0d0064822010a069022fe83cc1ae0d5064826410a054d405382140a8028013e002d010007402080ec07003701a8093a01b00d705b82c01520a004c822010a028e8070837c1ae0c904c82140900188003f41c20db06c035c1a00a0b805802a414808801b809c00ffe0fd06b832418009903001031183300b404c01d7402a414808802000dc050027003e7832415e0ad050022010bd00b705682a41100850147403001700b7054822008002e0146b02d813c097042801ff41d80da05682a413c08501667832415e0ad0500230111d00d8068032416e0a004c8214090018d006082e016c0b0052826411008500c001f601ac0d00670324188088043015c09e048003ec03581a00ce0648310110086024011b8010a0600036c63258320090042ce057027811e085,0x1b1c1aac19ee197e18e71877182117a41727166915f9157b151814b5144413ee1397132612b6123911d6117f112910d2106110180f8d0f290ec60e3c0dcb0d750cc40c6e0be30b4c0ace0a3709c70998094208df087c083307b6072c06bc065805f50592055304e3048d043703c7037e031b02c5024801be012700aa007b003c0000) else (0xddc57d051016808404101d0088043d00d806a03401980c906302e01520a604402100aa04d0144001fa0e106803341920990306a02100e805c02c01540a2044012005000b9c0cc0308147fc1e20e10678324132060c005401e4072035d5066832418c09902466832415e0ad0500238111d00d506803241600ac050026410e0840240063601a00c906303101100550228017c41de07f037fb03601ae0d2064825810e0568003f41d80e607203701780ad05202880f802cd80680324188088043812008ffa0f1070035419206000680175010807903081600aa04d01a8090010005d7064829813208e043c2014009e04401780b404802000a002000bfa0fb0798278138087ad20a20490218109e20d806803001500a2050026411008604202000a003801a8080031e20e106483001500a204c824810c084040014007003501050410804401a80b40480190040017001580a8040014008203801a80bc05a0290100017f818008003f81e80e205e02080e005e020f107002c40c002c9484001fe0fd07883b01d00e006801c00c00500180080010005da05d82b013c09c04380b000929042013409202400a002000be20c0058810005d5805a01d00b003c01c0030013c41c00b103000bbf41d80da05802bc15a0a404f0270118087c9062830008a0400035501a807902e015408803500cd041980ac042011006a02900a002000b0007083601a00a002f815c09f4e087014809ff819c0c004001fc0ec07102f014009e04602080f8070030fe06702000fe07602f014009e04602080bfb817c0af054829810e02efe077037c1800b605782a414c08e03f80dc05dc20df05b01f809c036aa81a00b00500248118088008a7033816c0ae03f81780a004601b70837c1ac0c9063830015c08704001fc0ac05002080e004141042011006a02d00c802000bfa0f106482a40fe06f027fb03781ae0c904c821c0adfc0ef07002b80fe07903b01840ae05001b80bc04dd00b805782a4144092045021c051fe0d7067832415e04ee806c03401920c6044015c09e047bf03f81de08003f815c09e04101bf8030010007f03881a00a004101c00bc041ae0c9053025811c088043fc03c00fe07903b01d00e206802c014005fac0bf05b025c10a057f006602000e206802e014009a044016f0837c1ac0c9062826410a05700c4001c20d8068030415209904281800815506b01d80bc05802b811802d56094035815007603401780b005701a80c0052007,0x1c081b951ad71a7319e919ba1964192818df188917f21782175316f0165815f51592150814bf143513ec13ad12d5121711a611021078103c0f700f0d0ea90e6d0e0a0dce0d440cfb0c970c190bb50b860ac80a3e09e80951090808a408330775071106bb066505c10551050804980427039d034702bd027401f70187010900a50000))) else (if page < 40 then (0xe806a83401920b5050026410e04800c6b832416a0a004c821c0319c06e03401780b0057028013c0920440070023001620af02000b3841920b8054826410e07903881a4031b80bc05a828013a0990464001fa0e106803241740a004f026410e060fe06302a0132088043810407e028a004a01800a804001a008203801800b405202000680233818008003f818409e04602080e005ffc0fd07883a01c20d806b034019c0b0050023410e07002f7a03b01d00e506202925205002680c004000e0040017fc1bc0b7050027c12c08ef106802bc14008c044021e000ff07e83c41d20d706482f814407e038f883841920b5054826410e02800c5401a00a004f01c00dc06002f0148080018008fe06f836819c09904b821c0bdd80bc056829014202cff07b03681700b705a827813209604a8248114036ddc57d051016808404101e80e805a02200f6002b810006e02080f807603801800bc05a00eff07083681a00af056829813c08e044021c05dfe0bb05782b414c08e0177683501980c50425bc06a02d013c09c04a821c0aa0120057f03e01cc0d605f02e016e0a604b01d806dfc0c004001fc0ec05e027810407002f0107c03c010007f03c81c40d0058028013c0700370187403941aa0d00648318133fe0de05b828013e09904762505d00eb0882d0069ba0cc056023410e00cf606482a013208703f81840be028f106c03401920c604401e40d2029f405e02d41640a404c80d3f41f60e607202ec145fa0fb07503981c80bb0514001fa0f4078838419a0bc03e6ee2be82880ba05a02100f407402200f7f038010007f03b01b80c205e02c014007c020ac0540104063e20e807083401920c604c81c40c3d00b805a82b815208801700b00510007883b01d00d006782c00dffa0e506282f01700b504a00d3a01a00c906302200d205502280173c1920b404c821c06c0340176ee2be82880c205d026810807a03a011007bb817c0bb05782b411c02ecf066832415e0ad0500223771884afa0c0051016808001cddc6212de15f418005a0200073841920b504c8258031fc0f004001fc0ec07103401780a003701800bff81dc0c005b02bc15a0a604f02380fe0370177f83f41c20cf06482640c1fc0c004081e40e3fc0d605b01e40eff60df05d82c015e0a604e023810e02ef805402000f207603401600700300148090011ac08403b01780b0057023011004801600a0030010005,0x1b681aeb1a9519fe19c2194518ef186417f4174216c5160715be155a150414ae142313b3131c12b9127011cc113f10a810110fbb0f7f0eff0e750deb0d470cf10c9b0c760c510c080b980b280ad20a890a3309cf094f08b80889081907a9074506e20672060f0582052c04d60470040a03c1032a0293023d020101c5014800b10000) else (if page < 41 then (0x15c09e04e021c10802e0027f03f41e20a404601f808203d01a80b2800c003f81e408203801b80c0041b00d505b82d41320880438063801b00d706482a0132084034018008804101c0084030008002e702000fe07103601a00bc050027811806000efe07e83c41a00c005802000fe076034817808203e01c00c0041ae0b505482801320880428063f41760b605802bc14808c01b00b3c019c07f03c81c40d005e027811806000ee106f83601ae0d5064826410a04800c4001fa0f407303901b80bc05d82880f950084034011007003501800a402800c0040017e41c20c9054826410a04800c7802a010007f03881a00a003801800bc052007ac05401f40d004d02080e005a029006002000bfe0f1070029811c06002080fc06fc20df067833015e0ab04e023410ffc0e106f83381980c005b02000ec07102601180820380187f037c1ac0ce06002fc16c05e020db028813c09c04902281080360027c83801b00d5050026411006001a0062d8150076034010407003701780a402c008ff07e83c41d80e906a83241780a203e6c02dc16a09904a022010e018ff07e83c41d80d005781c3f41e60d806a82e814209904a0248114054fe06002000fe076037017808203801b80c0041b00d006482d01500a5051022010804801a80a400bfa0f306d83601aa0c402a7e83cc1b60d806a82500a9a20c90380182e20a803400e005e029003f0032418a06002a0132500a803400e0060023ee83f40c3fe0d7057828013e099e106482d413203700b801e800c003f81e40820380178082800c003e81e40820380168083841ac0c905a827813208500c001f5819c0cc02b0147c41920b5054826410a028f106c035819c0c9054825411008604281180514c06601ac0b804f02680b6a010806802a813407003001680a4028005a0030010004101b80c005a01dda06702ec13c09c042813800df00f004001fc0f207103401600ae04f01c00c3f41e20c005a821408002cfd078834016007f03781a72615f42800db060028810007f02080e006002d0110083c41920b70548290132028d406703300a8051ad014e094033815008a04301b80d005e028013c070030014802bf81e20e106f833c1800b605782980fe0370175200d005802a813c09a049004001fc41d00b5054826410a028b604301e40ae04f01f00e006e026004001fa01c20d006482e01320850240063841920b804c8250031dc0be05782a814c02efd07c032413208703c8163fc1e20c005b821c08002e,0x1c511bfb1b7e1b0d1aaa19df1948187d181a17aa172016a31625158e152b149413fd138d131d125f11ef117f110210780ffb0f980f420eb80e210d7d0d270cd10ca20c4b0c020bb80b950b4c0af60a920a2e09be0982092c0895083e07b4075006ed0656060005aa04f604a00464039602ff028e023801ae013e00f500ac00560000) else (0x1ac0b604b82140ac006d606002a014a08003e81a00ac03801a8080011e20e506c03241100850245402180d004f02300e006e030014805800ff80ce06602e816c0ae05602a013c09c04282000fa074034018408c03801b80d4052016fc06603001580a804001f40e805c02080e0050020db06c035c1aa0cd06202500a9f80f1076830015a08003e81e40e805c02681100820350107703581760b005302380ac02ee006a832413208503000d4052025e106f83741ac0d506482d813209704a0214031c20d7068030013208103e81e40c0040a804301a008c0380148098048016007001f601ae0d506483001500a004c82140d004602000e00600180075402180d004601c00dc06002900b003800f41067033015008501800b40500200046002d00fa07902080e006a0300120080029800a804302000d004602080f007003701800a402c007fc06a83381920c0054026410a08003f81f00d004d02301040700350104001c20d6068032414009904a02140c005700c4a01aa0c906002a014009904281e40d006002a010006001894030016c0a80340100070030014801e520c004001f408203801680830015a0a504282000d004101e00e00600290100023a41b00a8050026411008604001e40e806802b811807003001780a4030007fc07803a41c20dc06c03401800a004001e40c1b00cd06482d414009904280d4031b00b505482801320880428063e01700b0054829011008604001fc0f2074034011806e03500b0038010007fc07802000fa07403881a00aa04d01e00c2d015007d03a01a007003501680a4028008fc07883341800b4052027010a0400167e03c01b40cd06483001680af054029013c09904282000e806802e014008002cfc07801f40f207103401700a0035016ea030016c07f03c8150082038014808002c007fc066030010007d03a017009a04402080e005bf80ce04281f001ff80ac04001f40e805c026810406002d0127c030010007f03c81d00d004101e00e006ff00c406002e416c0ad054026412e08804280e3f019c0ae03e003ff019808003e81d00b8050026811008202dce054021405000fa804301a008c03801800a404c016007001fb01760af056829011802cfc07683301920c506002140fa07903a01540a004d02080d7f018008003e81d00d805c02080f8078038fc06683001680b0056829013808c03680f0059fe0fb07303901760a2c105f82d807f2905601f40d803501680a40190007e83c41cc0e406c03541a00cc05802b0144099046822810e08403e01c00a800cfe07e83c019c0c005401e40d004001c00dc009920b804c825810c08402a00d0031ae0c905c02d813208402a00d80680188c03f817409604101f80e805801c0090034014004c005b01fc0f204101c00dc060026010005b7715f414405f025810807402200f0073541920a404c822010a00dd706482dc16a09904280636019e0c905482801320960438120031b00d706483101520a004c821c090018f107383601ae0c904401228813c09c043021000c004,0x227d2234219d214720bd1fa41f001e9d1ddf1d7c1d0c1c751bf81b6e1aa31a19199b19111860177b16e3162415a61542149e13ac131512a51242115010c6103c0fbf0ec00e430dac0d150cd90c4f0bc50b2e0af20a680a2c09a2094c088e0804076d072406f50691058404ed047d0400035c02d2025201fc01a6012900ac00560000)))) else (if page < 45 then (if page < 43 then (0x1c20df06e835c1a80c9050026410e08400c4a01920c605782a012c08703400e00600290045381e20ef06702a00bc05002300a001dc20dd06c03541920b8050026410e04800c5402100d004d02200e006a0300148050010005b0038010007d030817809a020d5064831418004c0207f838415e0a004f825811d4006002000fa04101d80e006fd00d606603001680b005682a414c09c044021c10807d03c815808804101c00500180088003c41d00d005801f40e006d026f402f81600af05682a414c08e0468220082031fe05b02b808203ffe06702d81680ae04001d80bc05002300d3e018008003f81f40f206802080e006e035f806002000fa07903b01a008203801a80c0041e20d806a83241800a8051026410808003e81e40ec068030015c09004000c4041e20e9070830016c0af053027811c04101b80bbfc1e20e106c034015e0ad053027812408e04682280c002eddc57d094833814405e027813408c04202080e80600220070030011fc0e106f83681ac0ce04f01ffc41ac0d0066030014008e044021c10808003e815808804101c00d405202000a00234a029002ff03301920c705a021c10007602b810406802ff107703a01a00b005782b414c08e04681c005de20ef06f830015e08003f81d80bc04101f00f0071fc0f107703a01a00ce06002dc15e0ad053023811a08003f81d80bc05002781180820380187f03c41de0c004001fc0ec05e02080f80700300106c02dc16a0a004c8250110087fe077030016c0b0057829813c08e02080dc05d7e07f02000fe07d03b01d40da05e01f7f03c41cc0e407003541920c506002d816a0a8053028813c094049023811408404001f40ec068030015c0a804101c00d0052016f105882a00fa068026810407002e0148016b404001e80f107703981c80dd06803301760b505802a01440a004a023811008703e81a00b8050026811007003401800bc05200e002ff83c41dc0bb057829811c02ee607203701b00d506602e816a0af055828813c09c04a023410e054ff07883bc1ac0ce05b01780ac0500230104053ac0d403c81640337e0a003f818008003f81f40ec06402f010808203e01c00c004e022009002bc41920b4057821c0fe05f02b80d2d015007403400f007003501800a4028005be03f010007f03e81d00b604d01e6b027010e08402b00129a0ce02f014009e04a023003bf818008003f81d80ae04f02080e005e0208003c41dc0d005801f40da04dff07a03c41de0e406f83481760b50517c83c41c20d806a83241400950440180091e20d806483001680a8050026412808702400e0031800b403e81e408203801a802400bf80cc03e003400bae0d0064826410e0590228016980cc03e816c0a004f0268110019920c6057825810e027a003f81800b405702000fa04101c00c00412807002d01500a204201a00c004101c7883401800a80510280124088043021010007f03e81a0071980c004001f40b805002681100820380168083c41a00ad050027411c088d8060028013208804201e40720298e02f813809603a0170078038012007802800dfe0f107303901b00d706a831816a0af056828814209904b02481140560167f037c0c205fa0838010006102f01700a0020,0x24912407236f22f1226721d0216c212320cd20691f501edf1e481e0c1d821cf81c611b6f1aca1a0c193118ce17c2179f1708167115cd14a7140313a01309128b10f010660ebb0e580d800ce90cad0bba0b4a0ac00a4f0a0609a2091808b4083707ad07090699065d05fa0589054004b50437037902e2028c021c0185009300640000) else (if page < 44 then (0xfc07603541920c005802a013008c04282000d003801a80800313207902ccd82000fe06082e016c0b005001fc0f203801b809802d7e07f037c1900ae04001fc0ec04f02400dee815f414409e04e008ae00f003e81e40e206802680c3841b80d806b833c140060f1073038019e0be05b02a014408603000dc05c029ff07083601aa0cd0500183c0198084038012408be00cc0288126fc0fe04001fc0f407602780fb7715f42980cc05101f40a004f026811008404101d008804200ce0607d03901b40cc04dd806002a01440a004c81e40c005402000e4031c20d806a830013208103c81800ad0007083701b00d7030017ff01e00e106e03601a00c005c82801000790305402180d004f02480e006e030014805800f9c0cc05b02a012408604281a009804901c00a402d2c05601f409a04101800b404969c1500a203d812c074028011007ad015007d03c81a007803801a80c0052014002ca01b40be05a02c01500a60510278138087034010407003701a00a4011fc0f106002d81600af053027811c07f037810406e02e94830010007d02080f806e035da05a82c015e0ad05202781380920460228059760b505802bc15a0a404600b2520c004001f408203e01c00b6000f1074034016007f03801be000ff07e83c81e20d005482880e19e0cd05682a4140088043f0303f81c80de06a032013ffc1e20e006b821c0c004ec005a01f40f204502080e006a03001000178019c0b605402140d0060024810402c007ff07883841b00af053027812408e04682280c002ecc064031414a0840268017e01e20c806002a410e08003c81d80e806802400f0070037e106f03601aa0cd0500183f819c0c003f81e40ec07102f013c08c04101c00dc061f00f004001f40f2071034015c09a03801a80c3f81fa0e106c035c1a00c005802b414809c04c824811808a04402141000600166c035c14009904a02200b2017b405401d007803801a80b405202600a0023c419a0ad05002381114106002d00fa079028010406a030010005001c005e006702000c205e02d814009e04d023008001dfc0f806f03601ae0b6054829c12c08703b015bfc1fa0f107603a01aa0d005802b414409e04e024811407cff07e83c41d80d505e027813809204501f2fc0fe07882dc1600af055029811c08003f81d80bc02ee805802bc15a0a9044021c0d2025ff07882bc15208702080fc05dfe0f106b834019008702701238019c08003f81b80c205b027813408c020c005402000fa06802080e005a0290100017f01d80c005a02b415209c04602140fa0350167f83f41f40f106b82f815e07e8003fc1dc0e406f035c1820bd05c82b414409e04902280fdf40e106e036c1ae0d20657f83c41820b605802bc15a0a8051023810c07002000dc05c029ff07c03c41a00c806082bc15a0a8050023c10a070034010005d79043013c08c0370148058010007,0x20b01fe51fc31f111e861e3a1dd61d801cdc1c861c3d1c0e1baa1adc1a9019f919891932189b1811176d1709169615ff151914681404136d130a12a6124211d1117b112210cc10420fb80f140ebe0e000daa0cf90c620b630b000a760a2d098808f1085a079c0712066005f0058d052a04a00416037f031c025d0207013c00710000) else (0x13205901c8074034019808aa40d203901680a805302145812c03600f006002e0068a02500a803400e006002b920c6057829812c087d5064829012808c042e683101480940440217c41dc0e807083040e19e0c90530258110087f106482a414c0a401470832413209604a0063b41680a504200b4049c80b405602a014a024e405602a014a0840127202d01500a50420093901680ac0528210049cc0b605702a014e026e605b02a014e0860137302d815c0a7043009b1814c096047022010f6809c04c0254108014d605b027812e08600b5b0278130097043005b5816c09e04c025c02dd40da066032c095d40da067032c095e40da06b034c0a5f008604201e3fc1e20e106c035c1800b0054026010006803000f0070018003fe03c41ba0c005a02b413008503c81a00b803801600a40400180046402e80fe07d03d81980c804800e7083701b00d7068027c0c1c20d706402dc13e0480177e03841ba0d506403000f207402400e005a020e106b82dc15e09fe106b82dc15e09f0477f83c41c20dc06b83540c17c07e03c41c20dd06a83001680ad052023010007d03a010406a02ce106a834019208b04301500998007d03c814009e04d02080e006002f0168080011d00e106a83401920850247f03c41800b605802a014408b04300bbe81e60d706a82dc16bf40f1075832815e0adfe07e03ec1b40ba03f81f7f010a07c0036001f40f20500268104070030016808001c0088003f01e20d0067030016008003e81e40b804f026811808203801a80bc04000e00477c1c20d7fc07883b01d00d006702c015a0a404602000fe07d03a01c00b804f026811808203801800b004000e00478837019a0c90568214099dacb2612907883541a00c004282000a004101c00c005a0200070022c983c41c20d50568214099b00d706001e40c2059ad054826011008703c8104072018e006c035c18007902cc6013009704380e004001900a00237715f414407d02d010808203d01d008803dd80d506803341920ba04f024811808a04281330010007f028013c08203801800bc04000c0047983701b00d706a82d4128054d50648300150098046021410006801c00b404a02000c4a41c00cc04001840b804f02681100600200060022c014c070033010006102e014009e04d022008001e00c,0x1a2519ce1977192018c91880183717ee17a5175c171316ca1681163815ef15a6155d151414cb1482143913f013a7135e131512d9129d126112321167108f101f0fc90f730edc0ea00e570e010d280cc50c210bcb0b4e0b050abc0a660a3709a008930870072306cd05f20599055004e00497042603990302026b0208015700b20000))) else (if page < 46 then (0xa0030010007f02080f0076038bf03f81e20af056829811c08003f81e80ec05e02080bac983fc1e20e106c035415e0ad051028013808e030010805c022e0607d03c81d40d406603270307f030010007f03e81d80c805e027810407c0380180083f81e20c005b02c014c09e04c023810007f03c815c070030017008003164c2000ff07083601aa0d005d028813c09c04902280c00420116002a00fa06802080e006e02f01480800114007e83c41800ad054029011808003401040700350148080011fc0d7066031c13008704001e80ec06802e014009203e00c0030011e20e705d82c015e0870174a01500a704381a00700300148023981c80d706a82ec16e0b505682ac145e20e106b826010e07f03780bc031c20d505a82b413be20e7070835c18c0980470138031e20eb05e02ec15a08c0166a82ec1700b50568290068033a0826011e08702680c00400180046702600a204d00c7f83c41cc0e4070836c1ae0b7057828bf41e20e106c035c1800ad051026010a07903a01a00c005502400e005802900c4001c20d806b834017a0ba04f8248114060b260e106d03601ae0d005102700fa06002e813408402200f5a707e033016a0a4051027411808804282000fe07d03a01b00b8055028013408402200f0032c983f01ba0d4066028813805c01d008803c01ccc056027011a084ce057027811e086f205d02d8166032ea05d02b015602aa504280d404b4e087017009f8019c0cc028f002100c0004fe07b81e40efda0cc03680b7a415206902467632583000819d0c920c00207483240f2069808384102041a704380dc04f7e04101fd6906a0153e41ea07d03ad181e40b3e20a301f80df0015008002080f006e03001780a4048008aa826010805802200e004801900a0017e41e20e106b834019209904b8180091fe0f907883a01aa0b805b81e2e007f03e81c40dc06802680c2c007f03c81840b80580278083fc1c20be04f826410e01eec070836c19e0cd0460133e41aa0b8050026410a018fd07c83c41d80c905801c3e41aa0b504c8258110018d806a830416a0990440063541920b805a826412c0189502a80d403a01600ac0453205901c8074036019808a880c40320150098048022c9814c06601b00a004e006,0x19881924187217a4174b168a15a514d7144d138112a9125311e2116510f510b910490ff30f900f1f0ee30e660d670cdc0c1b0af20a580a1c09e009a409680939090a08db08ac087d084e081f07ed07bb078c075c072d070b06e606b70695066605dc055e04e1047e041a03b60360030a02b4025e020801b2015c010500ae00570000) else (if page < 47 then (0xf106c035c1520980438120031e20d806b83241520880438123c41aa0c004301e40b3fa0dc06c03541a40b504a0152fc0fe04001fc0f204f025810406e00fe805b82d41600af05482901118008404001f408804101c00d40520190060017000fa079027813408203801800b4040008003d9307e03e01c20d806b83541a00ce06002b014409e03f81f40f2068030014009e04d023010808203801a80b405202200f007002400e006002ac984b41c20d806b83541a00c0051027810007f03e81800ba04d021010407803801a80c004401cfc07883841ba0da06a83001520a204c02000fe07d036014009a04101e00e003c01c00c0033f018007d03c81b00b804101f00e006bfa0f106d02a413c09804280b0031f80f107403841ba0d506002c015a0a103e81e40e807002681100820350105a82a414809803f810407e02800c6002d813007f03c81040700300130080030016f207883bc1cc0e4067828b1182740fe07d03d810b8183f01e20e106002b415209803f81f40f206802e013408203801a80c0040018c805102780b404801d0078039e60b70390168074036019808803c01c009002a000ff07883781ae0d505d82d41600ad052028811802cbce0da05d01fc0fa07b0217e033818007f03e81e409e04d0230104070035018008001c0088003fc1e40f107403981c80d005802b4145e20c005401e40b3e20e106c03581aa0d0067021c10806002b0013a01b00d7068032414408702470303901a80c8029013801f841aa0ac054026011008503e81a009804101c0060018008e0607f03c81dc0d4064fa05f02f01760b205780af500f205902bfe03c41d80d006702b414808c04001fc0fa07903a01a40a004f026811808203801600a404000e00470307e03c41da0e607203381980ad04001f40e8066032017009e04d023011001dc0c1fe0f107303901c20d0067033015a08003e81e40e806902e013c09a04602200a401d900c005a02100fa07902400e00520190060017f81f80ea070836c1b00d706a832812c07f03e815bb01b80d806b83541a00ce06683201880c0058029811c08c04201f40f205402400e005c02900c8017f81c20d806a83401980c005002000fe07903b01b80c0050027813408804101c00dc06002000600228209c03e813408202000e8064018005a082700b803c010007403200c002d301e20e8068033015e0ad03801bc0a004f026811001e00cbf03f81c20dc06d834819408003f81f40f2076037010406ffc0d6066030016c0b0053027811c08003e81e40ec056028013c0880380180080018008ff07883a01c20d806b034019c0cc05681c00c005602781180880300100030011e20e106c035418007c0300084033fc0fd07883841be0d606a832418e0af056828813c08e04381fc0f802eff07e83c41c20df06a82b413c09c04902280f9800b605401fc0f206802000e005e01600470307e03300fe07d03d01e40ee05c02c814009a04400664c2be85001b60c005d028810007f03e81040700300110082000ff07083601aa0d005782b414c09e044021c0c002ea082700fa04d020808003a0140067883ac15e0ad053023805de60d806b835416e0b5053027012c092045015806dd80dc06c035c1aa0d006703341880b505802bc14c08e046015005dfc0f807303841b00d706302d813e08703b015a000e106c035c1aa0d005d02781380920450182fc0fe04001fc0f407602f813c07dfe0f105b82c015e0870177b03841ae0d5067825810e056f107083601ae0d506682b41480a004e02481140600166002000fe04f02681040700300178080018008,0x28c4286127fe27b5275226d4267125da2543237e2248212220a520351f431ed31e3c1de61d9a1c981c351b9e1aec1a9319c8193d1901186a180717ae16f016a4164e161f14df13dd12c1122a118610460f060e880e170d580c990b800a810a11092c0895080b0757069605e40573051d047903a1030a0272020101ab014800970000) else (0xfe07e03c41c20dc06c035c1aa0d006002d015a0a90510278130092045021c0fe07d03c81a00c005902b012407002800c0028010005fe070836c1b00d706a82dc10e08003c81d00d005602801240880380047f03c41c20dc06c035c1800a904c01f40f206803000e006e03500c4001e20ee074034016007f037813ff81e20ec07083701b00d5066830015207f03e81e40d006002080e006e035f107083681800b705a02c015a0a6051027813008c044021c0fe07d03c814009e0380100060011e20d0060028013008f046022010e08003f814008203c0100060018008c005a01f40f204101c00d404000d002f203841b60d806b835419a0cb05b828810e056c005d82dc1600ad053026010e08003f814009e03c01c008003000c0045d82dc1600af056829810e02ebb05b82c015e0ad05300b801ff80f107083741b00d706a830015a0a9051026010e07d03c81a00c005602a00e0050018b705a82b415208804380a3f81e20e106d035c1980c005b02a41440a004e026010e07d03c81a00b804901f0078038018fe06602000fe07d03b016c0a004f026811007c00cf107783a41780bb05782b414802cfe07883841ae0cc064030015a0a904c021c0fa079034017009203e01c00c0040018ff07883841b00d706a83301800b505802b41480a2049022810007d03001700a004d0220104071f80f107083681b00d7066030015a0a9051027013008703e81e40d006002e00e006a018fc06602000fe07d03a016c0a004f026811007800c,0x11440f9c0eb70ddf0d6e0c7c0b490a6409e70950086b080807a5068c06360510046c03fc02f001bd00a40000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<3029 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (9008+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 9008 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 9008 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 9008 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 9008 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 9008 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 9008 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 9008 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 9008 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 9008 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 9008 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 9008 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 9008 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 9008 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 9008 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 9008 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 9008 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 9008 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 9008 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 9008 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 9008 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 9008 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 9008 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 9008 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 9008 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 9008 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 9008 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 9008 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 9008 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 9008 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 9008 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 9008 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 9008 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 9008 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 9008 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 9008 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 9008 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 9008 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 9008 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 9008 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 9008 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 9008 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val) < 9008 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val) < 9008 ∧ rawSeed (2688+i.val) = rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 64, refAt (2752+i.val) < 9008 ∧ rawSeed (2752+i.val) = rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg44 : ∀ i : Fin 64, refAt (2816+i.val) < 9008 ∧ rawSeed (2816+i.val) = rootMask (refAt (2816+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg45 : ∀ i : Fin 64, refAt (2880+i.val) < 9008 ∧ rawSeed (2880+i.val) = rootMask (refAt (2880+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg46 : ∀ i : Fin 64, refAt (2944+i.val) < 9008 ∧ rawSeed (2944+i.val) = rootMask (refAt (2944+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg47 : ∀ i : Fin 21, refAt (3008+i.val) < 9008 ∧ rawSeed (3008+i.val) = rootMask (refAt (3008+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 3029) : refAt (i) < 9008 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
        · by_cases hp45_46 : i < 2944
          · have h := seedPg45 ⟨i-2880,by omega⟩
            rw [show 2880+(i-2880)=i by omega] at h
            exact h
          · by_cases hp46_47 : i < 3008
            · have h := seedPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := seedPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9008, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<3029) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9008, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<3029
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177f050680f4c16da0acf056682d6c28f6018700d58338c15320143050885b6c20960cef00d181fbc006607f1015e805e4228e019b00d7822cc1182067b07014068e22da0b5b056682b3c2efe16370bd2822d408560ce30508822e4150608cf0a3d8283415320cef00a18061c209616db01d6806ac2dc60b6d0b208210410ea0d51069880f4c115608bb00db81ffc0346019b0bbb823041c06060b0af9842bc19360b0f08e681a2418fd01b7854c822e4150608cf0a3d80eb42dc6042b008980c7c117608ab08808279407a60b6d05ad8200c0ff60afb032f831fc239a058f05e5815a40a76172900db84da41c0608c08671c5b8c16da16410b1b822e415060a0d01e9822fc15f6065f02b98464c0292053b0671813f418fe048b0019811ac228e08b28671c22fc119e08b90089822ec11560841043a835441a62110104f282db4239a170b0b4981d5411820a9300db4316e09ba15fd0bbd845b42e9a05cd0bbf8283402fe020d045d822ac2d4a0acd042082b3c10ea0d5106988440413ca08b901e9858542c220ae904f682d6c0bde05ed02f3817cc0be2176b045f822c415320143050885e0c116a042b0bc28233c17ce044f02698316c14860a690536834d41a7609e1068583194239a10bf057e833a41b92171b008c85bb218cb04fd06714316e08560acf05668113c16b604d30876818f40c6e0ae907a882304081e08cf08b6822fc142208b9054185dfc141a03d303ff85c042e2208b30874830de15fe171285f3c233c117208b7008981ffc14860a69053685e320fff08cf045c8044c063e116d045f8284402860a99054180f4c16da0b5b0a3d85e1c0356034f01d68190c0ffe080100ca80d140cc6036d034e81ff60ffa03a4826ec57f42e9a177b02e685dfc02fe02190106822ec115616a5056682104159e087506a8834c4220209e5045c80f4c22da16150b0882ba4158a0b5b06ec822c42ed61637046782f9c116a0c5b0bd283054116e0a4302278451409ba11c885f3c2db422da08b901e985dfc1162176b0b20858dc15d20ac5056782b3416b60c6502078113c1ea204d304608428408d20be7061b8337c00860cb70521829a414da0deb0318818b40c22068b085882f361166110b089c822fc2b6a0bcc8858c233c22da08b10507822e402020a8101e98045418c6013901d680204057610b08885c113c159a08410567821d41aa20d310455822ec15d208b3099684f8c0a2e0af908e6442c6119e08b901e9821d4108208ab045d8045421620c6707ae43eee02020a8101e980c7c022614b30631804e4075a15430040432de1526116d04588283c1172010105408283428620f190677804e4030e08b305118575c01020ee7045f80b0402f2053d05e5832dc0b2211b08632c233c22da08b10507822e402020a8101e9821d4108208ab045d82db4116e031f00898318c075a110b0ab08290c14d20a6d0318818b40c22075507dd80e8c258a14b301b080d7c06c602cf0182831922ac3177f054980eb4116e08cf05b68590422da0a0d045c82ba416b611310677822cc1446044b0aa284da4258a0611064d8557425a704670903c111408c5110b845c822c4020203d30467822dc02260c6301d6804e4063e116d050782a0416da08c10b70815441602060b02c48010c19361369004081d54074a036d0a594316e22da08b901e985dfc1162176b0b1b8233c16da1641008082a04117608ab056682104159e087506a8834c4220209e5057482b1416b608b5018485e94008208b7022783d44239204dd08a28290c14d20a6d06f5818c40c5a0611062d8481c2eda14b4862dc22ac159a08410567821d41aa20d3104ef834dc1a7609e106858233c117208b10080822ec16da0ae9045f8316c2eba0af907ae84f8c11650c5b845f823041162116d045a80104119e08b9008082b3410820acf043a835441a6208ab045d82ba416b60c4908e6834f41a0a09e30688843cc1a2a0d19069380d8418b61259034583d7411660aff090043d76119e08b90b728045425a603a0862dc2b14159a0c5b07ae859a41702110b065b44516150203d308a28558405521743815d85d0a2ed70a0f045c804040bde05ed02f3817cc117e0a9900a180af42a1a0a430534829b418be176b0467437662bfa177b08b685d340b9a177f0506805fc159a08410567821d41aa20d31045c80f4c115608bb0b0a8584416b616a506ec81d4420060c1502f7838740cb60c9b052182c3c168a163708e68182c119e08c1054985e3c085617aa8bc7c5dfc152608cf08b68283415d20b5b045a85e94116e044f0bcf437662bfa174d0bbd817342efe017f010c808342c2a1611057485a942f2217a90bc7822e408561637046785d8c2dc60b6d0b20845b42efe0a0d056682104159e087506a8834c407a608ab045d822dc063e16e10bd68050c14220dd90bd8844c414860a690536837ac2da2178c8bd8c22dc085608b9057482b1416b608b3057f8112c2e2615450b368119c0ce6063d0874843842f5f059105e543766116e08b90215858dc119e17630b7182db42c820ae9056782b3415f617af032f82bec2efe0a93045b85b8c0856116d0506822e416da0ae9056782b3416b617ab089885c2c11660aff06ec45eb62efe0a930b1b8233c116e031f045c810ac2ec616e305b68590407a6116d057482b3c159a08bf057d8197c2326057300a4814ec2f5a17af8521818c427c617030308822cc020212d3070845b8616da0ae905ad823040aa20b010305816242dc20c9b034581d5408ce0ae106fe45eb6116e08b902158233c2ec616e308b685dfc141a08bb045582b3410820acf043a835441a62110104f280f4c16da0ae905ad85eac239a170b06f581d54161201b7053d822cc1bb3044b0aae8119a036f031f01e9851ec030e034f01d6805e4068a0153018280c042dee125500db837622f5708b9027e831fc09160a810507811ac2c1208b28bd4c57f40b9a16150b0885a942e9a177b0bbf808340432017f0bc8858dc119e0b6d0b20845b4141a0acd042082b3c2f51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x179f03f7c2bdc239901b78b1b8233c16da16410bbf82b3410820acf043a835441a6208b901e9822ac117608b7018f8044c2f4a08b5021585b8c03460a430534829b41bd606310316831240c220755069e8341413c60d110879834541a320d2701b080e8c075a03b7063180d14020203770b8182f9a034716370bd2822d4085608cf045c82a0c22da) (ReplayFast.packedGroup 1 0xfff013b06c78025c0ff704710b4341fc6117208b5007e80c24152608cf08b682834159a08410567821d41aa20d3101e9822ac117615bb0bcd85e9c2f2e))))
def a0 : List (Nat × Nat) := [(209,0x1e20e106e03601ae0d506002b41520a204c021c0fa07903401800a803801b80a4040018), (219,0xf107083701b00d706a830016c0ad054828813008703e81e40d006002a00e0052018), (622,0x1e20d706a83000fa07902c80e0050018), (1015,0x59306d02e815a0a204f0234084022), (1016,0x3f81e20e106c035c1aa0c005b82d01600ad053028813c098044021c0fa079034015809e04901c00c0040018), (1021,0x9502ec15a06a01d00b0056022), (1022,0xbf03f81de0c905482000fe07a03b012407c029), (1023,0x2820bb05702b40dc06a02d00f807403001780b004401e00e004801c00a), (1510,0x1e20ee06f83701b40d806b83541a00c805b82d41520a5051028013c09804b022010e08402a00b8030005), (1563,0x3c41d60af056829810e02e), (1581,0x1e20dd06b835418007d03c8164070018), (1586,0x6a82ec1700b705a82b4148034), (1627,0x3981c80dc06c035c1aa0c806002dc16a0b00560298144098044021c0fa079034015009e04901c0090040018), (1966,0x1fc0f1070835c18009804382000f405e01e00e005e018), (2013,0x3f81f00c005601fc0fa079034017808203801b80b404800c), (2136,0xfe07883841ae0c0056026010e07d03c817807002f0120078038018), (2181,0x1e20ee06d034019a0b7054828814009e04c021c05c018), (2210,0xe060f806002b00fe07d03c81a008203801a80b4040005), (2307,0x7402d41600a90530294110028), (2409,0x3a016a0b00548298110028), (2977,0x38181fc0fa07903b81b40d402d), (3029,0x1d80c005d82d41600ad052026011808003f814009e0380100060010005), (3031,0x7983701b00d706a831016a054)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f303d8817b4133207a302f781f340bce097501e981f44158a12190504829c410aa088d06a881eac0f3e079303da82db40f5e161f057481dd40f32106903c88258c063e011303e181e5c02c6078d006182cac168a0afd0307810342c4e0b1d0317837840ee20755029081f1c089610c1089c81de40aa6055102aa81e94220a079d03d0858a4073e0a830543829ec0ef6046703df81e1c0c7a068b0347843a40f7a049903dc816440d52047b023681e9c0b8a07c103ca81dfc1772078b025c81dac0012076c81cfc26641522097504d28044c063e0a1101e98262411be17010a3d833bc035603ad0bbb8067413ea17150699834e41a060d0900bf80d8406c6018d869384a0c1905017f8b8485bf20187006104b1825d4134a0113018f810ac158a121904cc8284414120a7101e982b3410aa0acf044683544131208df0afb82ccc1a060d090686843bc1a420d17006182b8415ca16ad02258114c126a0a7b078f85c04027e099b00628182c2e0a16dd0378837f2018704fd04b1825d4134a0113018f810ac13320ac5090c8282414e203d305b682ba4159a017f04cd815441602060b02c4816340cd61659086084da40ce211030b2780634190a09350694829ec1e3e09e50a47804d4027e03ad04f38015c005600c301d283514001204a301ae83524066f06a9025c405fe12c609a505628486413320a1104ba82ba416b60a9100bf8119c150616090a3d833bc126a01ab01d685ddc08d60199019ac198c1ff9017f84b18269412ea0335053d824d415fe017e819ac258c134a09750b04851ec19de09350511805fe2f12138c80b1c018412c6097504d28044c063e0ac5090c8284414120a7101e98262411be088d042a82ba416b60309007e800142ed2101d033180ae4055e013501c585c54192e002b01c0854b42ac6001501b18319c1b361759055280a2c08ce0ae50b86403ae16da0c5f03a281834161e0b450baa85c2a01a70ac50030848640bda09990508817c40bce0a0904ba829c407a60ae9056782b3416b6094d00028034c089e0f5104cd82a4401d609a5009282ccc2c76093500a9c29ec2e01012585628486412ea0125053d85e541269012584ba8253401fa03d30096858242b461793049a403ae00c20ae907a88266c081e05ed04cc817c40be605ef04ba80f4c16da0acf056682d6c18be0745030681b9c16120b450b8583d0424ea055505108588201a70ac5003084864129a000504ba803f4061205ed04cc828442e6e05f302f780f4c15d20b5b04b18034c134a031f00898318c2946013d01a78198c055e0c99005480d1409ee043106cd8118201a70ac5003084864129a000502f6826640be20975053882db4159e0acd05ad8317c0e8a1593058482d142e160a91093a829ec1e3e0a210ad14018615d2177c8027c17342c220b6d0b0a85d342ef60ae9056282d6c2d4a15fd045c845b407a6177f01068086402fe004f019b80cd401a600eb00738037c2c2608b707a1822d41162040f022783d440c86063d05408283c08d208c10021806dc2c6e164100c28290c145201250536837ac0c62062d030881a2c179a08cf046082a4c116a08b708b682834158a09ed0b72833ac073e016300a983b9c07560d59004a80fdc2cf200610b40406162c6e08cf0549845b411620a0f045c80404150208b7020782834099e04dd045f8050c057a15d700d3806141b0e057580cd805e6035e0178826ec58dc119e0b6d0b20845b411620a0f045c804041502040f050682b3410820acf043a835441a6208ab045d813742e1611cd03478163c0c060deb0bcc82f2c0b8e0b0f02ba805240aaa15d702dac061402f104dd845c82db416920af90bce82c72099f08b7045c81274099e0119028b804c41e3208b280dbc22c4150205ef02f6817cc034714b5045f4013e2bfa177b08b685d340b9a177f0506805fc0432020d045c80f4c2c220b6d0b0a82ba42d4a04dd062d858dc119e01a3045880404141e003300db822d4009e0a43051f829a414da06310316818440eaa0fbb0858822dc116610c502078134c1b960ee7089c816d40b760bcb02658052402320179015dc061c18c5004f88b6822c400660a0f045c804041506177f0506822ec11560acd042082b3c10ea0d5106988440413ca0ae905ad850c4026e013900c3801cc2bae008108c181154117e02c1015880aec192e004f045b8103c1ea208c1054983c6411660dcb0773844e402f20553029e832dc175f063d0361c1b0c175b043509f44013e07a614b3002785be2036f116d0458800cc141e1637046782db42c82177f045d822ac159a08410567821d41aa20d3108808279411720ae905ad85e94116e040f022783d4411820a9300db8290c14520a690536830541bd606310316818440eaa10b1045982bfc1dce113909f185dbc0b7608bf057c847341007051703f5c3774093501b7850780f4c16b6114f08a280b0405620c9680d1c2db42c820acd042082b3c10ea0d510698822ac11760b5b00db8113c0fd6042b0b718134c21da0637031e8068c14860deb0316847340d1e04fd0b73831940fda0ffc80d1c06dc0fd6042b056782b34089e0b5b0269843b40c7a06370b7185dfc15d20f51046082a4c081e1637046782db42c8208b90541845b4141a0841043a835441a6203d30455822ec0346171108748193c175e17ab040184734141e0deb0b0482c2417590baf845c8285c160e160905d6c5c4c116508038b71822ac117617ab024484734175e07ff85d681fc60b1e158683f5c2ba41ea208c10227858dc119e0b6d0b20822e41506177f056682104159e087506a8834c413be03d308b6822ac16b608b50184803f4006e17a503f88290c14520a690536830541bd60631069b818441a7609e106858200c15fe08b303ff85b94022a0f5d09e98318c06ba0361009e83644015a07eb0b424200e159a08410567821d41aa20d310455822ec16da0ae905ad8390c2b4a17830b68822fa0fff08cf043a82104115608b9045d822cc2dca011507ae8318c06c2035f01b181ffc217d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xeb8030825d415020b6d056782b3416b60c5f03a28564c16120b450b8582a442c6212748061c034c08560ac50030848640bda09990508817c40bce0a0904ba829c407a60ae9056782b3416b600eb04d28030c089e0f5107748266c15061701049a82bfc2c720cd705994030e00c20b5b056682b3c0be200d30215803ac134a0cbb03e781e0c0eee) (ReplayFast.packedGroup 1 0x5784b18044c15020ac5090c8266414220a0905388495c154a016304cd815440c160dfd086083214126a00570a474058e286201ab015e82a0407a60a910b7b832cc2c45))))
def a1 : List (Nat × Nat) := [(39,0x78835c1aa0c003e81e40b2018), (43,0xe060fe07c03c41c20d806b83301900c005b021c0fe07d03c81d80e406a03201700ac04802080e005a019), (48,0x3c41b00d706482a410e048), (97,0x1d407883841ba0d806b83541800ad054828813008703e81e40c005602400e0058019), (105,0x3c41c20dd06c035c1aa0c005a02b415209804381f40f206002b0120070019), (117,0x7f83c41c20d806b83541800ad054827010e07d03c818009a04801c00b4040008), (146,0x6403001760b705a02c015a0a604381fc0fa079028013c0900380100050018008), (169,0x30010007f02781340820380178080018008), (188,0x2900c8034014009e04b024811001e008), (191,0x5f81fc0f105782b414c08e04001fc0f4076027810407c02e), (194,0x3c41d20e407083701b00d706a83201800b805a82c01580a6051026011008704001f40d006002b015009e04901b0090040018), (198,0x31083681900ba02d012008403a), (209,0xfc06602b013008003e81d00b804101800b4048018), (219,0x3841ba0d5056026010007d03a0104048018), (349,0x52418008002080f8078038), (410,0x3c41780ad05502900da02c), (411,0x7983541780b50590290128034), (698,0x29814806603200d8068028013c09a049022003c018008), (730,0x9683200d00500248118088008), (865,0x3b01d00e506a831016a0a9), (1013,0x3d817c0bb05b82c015e0a604b023806c02e), (1016,0x3e81c20dc06d835c1aa0ca), (1023,0x7583841b80db06b83541940ab), (1025,0x1ec0bb05b82c015e0a604b023806c02e), (1494,0x3d01d80e8072831016a0a9), (1495,0x3c41d80e506a831016a0a9)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x105a482be41bee063109f181844126a13c7008a85aec063e0fbd02654000600c2091b04ba80404158a1219050782a0414e21431009c82d6c15d2044f002b8134c024a0081015880b04192e10a7020780f4c002a163701d682db4159e0acd0000824d415fe113902a98025c2e2210e900cbc11dc02ff066d024c4025e15d20f5104cd8269412ea03d3018f8044c012e15e8809ac18f4017b053b03614025e063e040f0574844e40aa60975008080f4c16b6036501b6858ac2b6610e906cd819b42169000185ad82ba4158a0061090c8246c089e00570269804941ea2099b0207825d407a60a710a18800542c6e09a505b685904075a0a0f008082a04159e0acd008a80b4c000200970b5d84f1c1d8e03a50131802f2024b00330719402f60272091b050780204214a03710b9685d62012f0e3d0265837e40999000185108269405a60975008a8113c075a013b009a82b1424320a09053880f4c15d2031f071084b141d8e03a507188326c04c607550bac8000400560c05005e80dbc012a15b303fa82fa200ef006105ad825d407a60a71048d850c4002a163704d280eb416da0ae904b180c7c00ee0b49057c857cc0c6213e30afc8266a00ef006105ad825d407a60a71048d850c4002a163704d28258c0226031f05628015c16da164101d6804e424320a0f054082b3c159a009704cd8096c0aa20b010305816241ec2058d02b3819c400860435086084da4166610a70874824d40a3e03a5038d8128400ee1607025a82f62012f006105ad825d407a60a71048d850c4002a163704d28258c0226031f05628015c16da164101d684864141e0a81050482ba4012e0935057f8112c1c7e1369033d8402c1d8e03a503088098c06c60631064d85d64161e155d0344800042e1e053d06ab800cc013b004302334025e00c209a504ba8258c0226031f05b68590414e2091b0a1880eb402720135056284864141e010105408282407a60ae905ad80b4c278e0e21076380e941c620263064d85d640eaa00010015830140826037101b7802042b66003300218366c00f7159f02334015e12ea0a710a1882a0424320a0904a6856ec2641001581c5806ac0272013505628486412360a0f008082a0414120a710574817bc0bda05f302f884eec133202bd0aeb8020c06fe09f704f982a3c1bda019700158301415220aa3086e8266c002a0e7b0bac40116009e02250bbd82b142e9a05cd00308486414120975053880f4c0422021d00178584416da1615057482b3c159a0b5b0b528015c2c6e164104d2801ec081e044f07a88266c008a0a1100a9824d415fe0cd7072185c4c2e160b3303a8837ac2e6a0b0f08b185e640cbe05690217818f42e660f528022c113c16da16410b1b8018415d20acf056682d6c13320afb032f842b40ae6053d029d85e64008a042b0b718134c1dd20b33063281fb418fd0045803082ba41ea2099b04d282db42c820ac5090c8282412ea0a7101e982b3c159a0b5b04a680014012e0b33052882d240c6213e30308824d414f60115067280b4c278e14df01d680e84063600450b214025e12ea0ac5090c825342f3600fd022780f4c024a0a4100968537c231e0431063f401ee009e02250ba685dec0b9a00610b0a8584400ae163704d282db42c820ac5090c8282412ea0a7101e980844005e16a50afe8258c063e007b05088025c085616e3012d8054c02fe0935054082bfc0896138d09b48027204b7006104b18269412ea0a7105b682ba416b6099b02a882c040c16058903388326c218207550345824d41bfa0a7b078f82b84190a013f06e18119a02ff16e3021582b1400c2121905088258c2c6e09a505b68590414120975053880f4c15d20acf056682d6c02a60935057f8112c271a1369004e82a0c08ce155d0343818b42e1600eb827e84f62013b097501e9829c4141209a505088054c126a0113018f851ec201603ad012d8098c02fe03630b9785d62012f0a1104d2825d40226031f05b68590414120a7101e982534061200fd000284074026a013d01c580eb4005600ab000a80274012e17590061c29442e29009781b0854b4074607510aef401ee009e02250ba685dec0b9a00610b0a8584400ae163704d28258c063e0b6d0b2082b1424320a0904ba829c407a60211010e800bc2d4a15fd04cc82bec0cbe10ad02b9814f40a7600c30b71803ac28620135004b801ec1336055105808182c0b12056703388326c21d207550b03837f40012160e804bc2b1400c212190507825d41502042b0b1b8269412c6011305b68590414120a71057482d6c126a0aff022584e341f0e136903398402c21d206110b038326c0012155d06ab800cc08cd007b84ba829c4286203ad01a7804ec158a1219050780404150209a5008980c7c141203d3057482d6c144202d309e383c5c1d8e03a507188098c192e17590000830141aae036f003d837c4012e0d9b0acb403ae2dc6042b0030826640cbe0afb0b1b8269412ea0963008982d6c090a00eb008384b5a01d7006104cc8197c15f60b5b02158121409120c7f0b1b8269412ea0963008982db42c820acf056685c0c1666170b05848163c2d26099b006980c1414f600ea8182c258c12ea0acf056682d6c126a044b0aae843b201d70ae9051080b4c21660455002482fc201a704af0256816b20187174d0bbd81734009e02250030826640cbe161105b68015c15f60573029e858542c6e09a504ba8044c158a12190504829c407a6002f057482d6c2bfa094d000285e842f36101d0bb98355c06760d9b02188496200af004f011285dec158a174d02e68018424320a0904ba829c407a60acd042a82b3c111a0d5104c48237c043a07a90108800bc2c2a1611057485a942bfa05ef02f68179c0be605f104cc8284401a6042b006182a040202163d0a1880af406720333018480c140602038b01bf803ac134a0e4b01b080d7c02c610ef06908345c1a5209e5002b83d4409a6099b063285c042c7e0b3280b1c33fc20d60d010683834341a5a0d0905958340c2bed005784d28015c12e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x104cc8575c13ee0043003b8113c012f04d30092401de00c20999015e8269412ea0a710a1880eb403560ac5090c8283c15020a0901e98258c063e025b05488588c2eee019a8000c2b1400c2091b002b82d6c12ea03d30538850c4002a163704d282db42c820139090c8283c02020a810574801dc081e044f07a88134c13360125004080b04026a) (ReplayFast.packedGroup 1 0x1857482b1416b616a50afe8013c005e0225010e8084400c20975090c80f4c14e20045048d82a0428620139000a858dc00ae))))
def a2 : List (Nat × Nat) := [(0,0x7883841b00d706a830015208703e81e40c0059), (61,0x7f03e01d00de06c035c16c0b0054829012c08804381d80ac028), (75,0xb705a82c01520a604400b404a005), (78,0xe805802a414c08801680a004a005), (94,0x3b01d00e506a833416a0a9), (97,0xa081f409a041010007402800c), (105,0x6e03601aa0d205e82e416a054), (117,0x3b01760b5056829014202c), (146,0x5c02c01520a604400b404a005), (177,0xc9057d0510270074022), (191,0x7883ac1600af055029811c02e), (203,0x7883ac1600af053023805c02b)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1065032182fcc1936152b058482d140a6a0c1302a78150c15ca09ab0504850b4142201f7049182a040376020304e78555c078a0b730a0c8355c26a200090bbc8255204070b6d030d8181c04c60b33084c824f203ef0ac50a9582844182609cd04be82b3c159a12cf0b8f84e24150e09cf0b8085c84264501358002800042e9a177b057482b14159e0acd05ad85a942bfa08b90462845b4119a0213010180824041a01f70463822f416da07510801830540bde106509318190c24c20bf3064d8290c16120b4502a78150c15ca0ae30073822fc11820a9105088097c026a08b10540806ec03fa0a0b01608233c2aae03c50a9385bd4263e100b0598822cc2d56011309968126c0cda16c503f4843a427921443026981f542cad02c184608231c16da0841043a835441a6208ab045d85bcc04c6109904594098e14420ec50819407f60c860ae9056282d6c2cda0463022285982026b08c502a18230404be08cd045c82b3c159a12cf0b8f84e24119e13c70b90822ca000b00010ba685dec15d20ac50b52804d4005e0225011380844044609c904cf825f416da0f3508328190c17e60a71029a8304c0a9e0adf02a182b9413560005049182a0402021431009c833640376174a8002c50b41356097d053880f4c13920b6d057482b14159e0acd05ad8390c2a560a0905088001408560467087682a0c09a6096b00fe84e1c139e17270b80851ec168a093d00d5833bc2e6202c70b95407f612fa0a8304d582b1415d209c905b682d6c1c86152b0508850b4159e0acd03a285c94055e01fd07ec831f41936061b0303854dc20a614ef0599407f61356097d00ca83fa403560a210655807b62b2a093c8002c26ac158a152b05088282412fa0ae904aa800142ad90135800085d342ef60ae9056282d6c2d4a15fd045c8231422da0213010180824041a01f70463822f416da0f3508328498c0c86126105f9814d40a9e0adf02a182b9415c608bf04608284415220135045882a04020202bd00dd80204027201a706f68039c28620a430318818b4163a06250b658233c163e0b270aab4039e01ce0f4280ddc00cc0086166c809ac2304117e0a9108b6828440c8608c705b682b3410820acf043a835441a6208b901e98231411560ae904f682d6c2c260e43009a8233c04ba132f045985c4c21d20aa90160806ec14860a29051e829a414da0c15031882c741a6a0d3b04f08342c03da08b5021585dd4116e132b008984da417e901ed8554822e407a608c1045f82a44118a08cf012e84cbc116608750420822ec16b60309007e85e0404c60cd70aa584da42a9a01b300868044c076201fd05e78364c2dfa167b085f807b40b26167c8131c22cc119e08b9045b84cac0226154c80ddc22e407a608c1045f82a44119e025d0997822cc15d20b6d05ad8390c2c26116d05088190c159a08410567821d41aa20d310562806ec085604670bba82a0c141608b70a3d8044c2b5e01ab067785cac201501bb8554822e407a608c1045f82a44119e025d0997822cc1422064305b6821d4108208ab05ad822d42a3a0309007e8098c14560a830543859b41dd60431077b85e0426d20bf500d980434022e011300dd8357c116e00ad000785d5a04c708b9045a803f407a608c1045f82a44119e025d0997822cc142208ab045d8098c025a0a1f00d580eb42dfa03630182822dc19ae13bf04f1834141a7a031b069a831241a760b2d0ba940c6e1422000f0b8a40c1604ba0a910ad785cac211902c1845c80f4c118208bf05488233c265e08b3046382db416b60e430508822ec1156110104f28190c0bde05e702f980b0414860a29051e829b4163a0d35069d827841a160305045a810ac2eea08b70089856bc17ea13690aa740c1607a60a91099780c2401fa00770bc0857941a4e02cf068c82fd41a2a16ab0086843cc0936046b069740b06118e05f3045c80f4c118208bf05488233c265e08b305088190c16b602c102158119c2eea0a830505822dc28f601ab01d6833bc2eee019c8160c231c0be605ef045c80f4c118208bf05488233c265e08b305088190c16da0b5b045a85474061200770717857942eca02cf058e80b0414561569008c82fd2058308cf016782d6c118e08b90184822fc0bde06430548817cc00ee0e2f0bb2803f411660b6d01e985d6c025a1731014580eb4116e166d023c85662026b0ae9046382db416b60e43045c8584c118208bf0548845b414220acd042082b3c10ea0d510698822ac11760745009a831f40c5a0c9b0b798290c04be025b053d828841d8a02630819810ac141604668131c22e407a608b50a8e803f42025025b89e7822ca026b08c703a2822e415d216130460822fc1522116d050882db416b605ef02f980114032a01bf003b822d40856046705418282c026a0a430514818bc266a01b3030c83b142e2e08b2809ac45b4117e0a11054880654035608b907f4832ac144200df8aca822ca00ef03d301848015e01fa0f8a8022c198c1c5e06968000c5dec158a0acf056685d3416b616a50afe817342c22161505b680004002a002f011285c8c00c20975090c8268c141207510801830540bde0e1d064d82c24161e0b450b1b82ccc0c1609a504cd80f14008a091b05408283c00ae06bf027f840e40e4e064b032c8195426b210e904cc8114c2e021385049a4015e123609a304ba8253401f2000509108010419aa065d009e83d64009f06c100544011613460975032d840441eaa0ef9035e81b040d7e0b61088782534090e000509114005616da0acf056682d6c1172116d0bbf82334141a07510801830540bde0e1d064d8290c16120b450b1b82ccc0c160611046782304078a0a93000a8011401ce00df07a1822d40c6e063d035f813fc28d1004588b6822c4141e08b905408233416b6160904598112c270a12010b75819b423120f5903938197409fe1229045a40056117208cf01e282b34159e0b33046682ba416b61613032d840441eaa0ef9035e81c542766110f022984d34270a08b28000c17342c2a16110ba6800042ef5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8c30121854341086087708e88287420ca054b056d822ec11560841043a835441a62110104f28119c21da17390b6a859140bfa04d305b8822dc2082000980108594a000b174d05ad85a942ef60acd056782b1415d200010002804d4005e0225010e8089c0422022304e48217c112a08e508648267c12fa09cd03a88400c182a05ef0b91835441e6a) (ReplayFast.packedGroup 1 0xfbc467c073a0caa809ac231418be0b4905a282d6c16da0745045e8190c2efe0bdf074583cd40a6e14830ba7849dc117203d3062e823040a5a08bf0548814e401ce))))
def a3 : List (Nat × Nat) := [(0,0x1e20d706a83000f2059), (2,0xf106a83000f2059), (4,0x2d813c09804b821806e007), (10,0x1e20e106c035c1aa0c0054828813008703e01e40c0018), (34,0x4001f80f107403401980b005682600da018), (39,0x2680fd07a835416803c01c00d4048014), (43,0xfc06602000fa07403601700a004d022010406a00c), (59,0x7e03300fa07903601700a004d022010406a00c), (111,0xff07882a413008702080fc05c018), (115,0x3a016009803c8104072018), (154,0x7f83c41c20d806a030015a0a9053028813007d03c81d00c00560240080030008), (221,0x3c41920a905300b404a005), (246,0xff078835815208702b010407e02e), (251,0x5002000ff07d036c1ae0c005f02dc0fa05f02080e0060020), (254,0xf107203241580a9053021c050024), (301,0x7f82ec15a0a604c023805c018), (305,0x8003fc1e20e8068033816005e028013c08c0300178080018008), (352,0x10007f83c41d00d806a83381600a60510278138098049023811406002f014008c0300100060018008), (397,0x14104e01f409a04101a808003a005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90d06cd82f4c1e720959099984ff41612130e800ec26c414220a9b011d8592413da098301ed829d4121a0a83043582284007e166300348339c27fa013700d2809f4188e160304b782c24025a019d013c829942de2156f00828541a00370b6b056382b240a660aeb05798433c1d3a0e0906cd824341142095904c1821ac11e20995067e8232c13a20a83006e803f4209a0e41053a80f6c13ca043d009684404026e0d4f0740801a2000b15fd0b5285d3416b600050b9f80074005e0225010e8089c0446153504ce8216c10ba097b0b548584415de0f3508328520c0c860c5d0030829c41cfe0f4d02a5826dc282a0c2306a5826a4143a14fb056d82b540a72001b04e2806a412420a81050a833bc042209c701e28075428f611b704b485dd412a5021183a882dac24ee05f90199406a61126097b042e82d6c259e01a9010982a1c0fe609c7050a83d4c19de147b04b44006e135216a9042d821741a9609b7073f825ec14e2001b0490807de15021770800dc308c0c860893042e8006c259e080901094006e2d52085b042e8352c136e0a1d04d48308c1cfe06430577825ec16b6001b04e3807dc1506166d07a984aac12d20017076c407de136e0a1d042e8216c2d520e7f04bd829c40c860aef05ad85d4412a601d50bba825a4002e148f0a5d84aac2cd901d5850e825ec12760c8101484006e12f603d30b548216c10ba0d4b04db8287413520c230a0a839fc14e2064305b582bbc11260b5b062f81d140c1a12770ba782d14169202470372817f4220e0b7102e28006c2ca612970b6b82a0c12760c8107628588403ee09530269843b2003b00050b9f85d3416b616a50afe821dc11720843074582314118601d5010f8085c04321611045e85dfc16da0f3508328520c0c860c5d05ef847440a6e0adb0296814e40a9600e70460822fc143a0a91000e822c4142a028b046681d4404220a43062f818b40c5e08cf02fc81844263e01b300df836c41c7611ce8108c22fc142a08b9054082a44143a0b5b03218039c1d160339046780f140422170108db833bc116608b50a3d85dd4116d0339880181d4411720a81045f8190c16da0e8b05ad849dc2212104502fc80ccc140e021101828483a06670a1506c083fa41c76065d05eb40c160a32158a8145c2304117e0a9105b6822e407a60243008080af42a1a0da90a5c8290c0356038d00df81d4418be062f063180e1c119e061101cd806ca003b0b5b045c822f40c8600e7046285dfc17be0e8b079a82b5415b60843043b8474429060b6d000e823340ea2065b096781a7c042607f30403859b4241e12590247814140915021383a8838740cb60b6d05ad84ac418fe16d30948406a60ea20b6d05ad8196c0d3e12cf0801841140cee0c7f03f98483a003b0b5b045c822f40c8600e7046285dfc17be0e8b062e83cd416da03d3000e8290c14620a6905368317c119e01a903a884b3c107e0fbf0951820240c1e176680d4c2f7c1c5a08c30296822fc048608b901e98230415220539056c82b5410860841043b821d41aa20d3104ef822ac1176013500d4859040c620d370b648180c1a7609e106858084c16660d2f06fa843cc020e0d150bc08376a0427052d045f822e407a605390121852b415aa0adb0ae48529c294a08b480d4c14b4117e08b901e9814e4118602430a5682b5415b608430420821dc10ea0d5106988277c1d1608ab045d85b34167211c10713852942d9e08b4809ac03d406c6010d06318017e07160380800ec230c118a177f05ef822f41d160f350296822fc048608b901e98190c18ba08c105488210c10ee11d1050e82d6c01ce106502a5814e415b20ad5056d814dc29060b6d043a821041156150d009a8233c00be0a33051c82a0c150e166d07a98483c1dd608b7022680c7c02260ecf0bc580074027e064f07c683e7c29e210e9007a80414035208b50106c2aa41b2200c580628080e094a167e809fc3e5c0d39005f845c80f4c118208bf054882d6c01ce08c30121854341086087708e88287417be0b6d01068084404060fe905098084c2c82005f03a8838742ecd005f85ad822e401ce08c10421821dc23a20a1d01e98230c04860211010182f7c2ea208b5002f82d240a060e36802fc2db42c8208b901e98210c10ee11d1050e82d6c01ce0bdf0461804fc08b6005f0182822d416da164104618210c11720877045b8596c022615c90a5182ccc020e0603072a81d541935013f845a822e407a60b5b007383a2c10ea08410421822ac10ee0f53090785d8c116e044d0ae4804bc2946031f0a4782ccc027e038b007a8041c018a001d052b839241b22104f0b3f8129421d1021385ad822e401ce08c1045f8210c10ee11d1050e80f4c1186024301088080c17be0b6d0745808242ea208b5010982c7c1c860b3907c085b2204270a1d045c8039c0426005f014580c16089208b30148c0b4c28660115060340a2e118608bf0121822e407a608430420821dc10ea0d510698822ac116e147b018f8044c291e013f01c580314003a0385054685b32042708c3045f8090c117203d300738210c10820877043a835441a620e8b045583d4c241e1763045b811342946148f007a800742d990211845c8039c1d160a0704fd827e41ea617608106c2d6c117200e7045d822ac10860841043b821d41aa20d3108808279416da10ff06a983a2c08ce10ed074080834100a12ce8106c22e407a608c1045f82a442a1a1751045a8134c09ca08b70a3d80c7c069e03450b9e80a440516173a8104c1c8c2561020385b68198c055e0eeb0b0e404d6117203d3045e8190c118a0e8b062e823042efe0bdf079a814b4117e0a91029c82d6c01ce08c301218543420ca054b029b8210c10ee11d10a4182db410ea08ab045d843fc1aa60841062f81d1424ee174f05a282d2404120b71082080024252e0a8307408080c026902098bb3817f2040708c50372818340e8a08c10421821dc23a208b9088382dc42082000902288131403ee0679039d40026001208b680fbc2874082a04c507f3835ac03ed) (ReplayFast.packedGroup 3 0x12ac2fcc2c920c1105f0814c4187616bf061080f6c04760247060e803f401ba024d860882f8415060a750b2482d5c16d61355009680a0404f20fa70126809541b420f2503a081b540836124d0ba74091e09ce06b90b468089e0b820704810fc2f841e0e0c1c810cc282c140e0cfb09ab82c8416521480810bc2dac0c82090d04c1859240a920401091784dc40a6a00f50109c03a401ba01a98b448256201eb064104d8827b410da086b045182284132a08f1067e8413413ca110106a7839941422090d074082a6c0476098301ed829d41aa20a830017804dc034a027d0623804b4033a02790532803d4020a148c8017c10040c82))
def a4 : List (Nat × Nat) := [(2,0x7883000f2059), (4,0x2d813c09804b8218030007), (13,0x3c41c00d806b83541920c005682a014408503e81e0090018), (14,0x3e01c80e006c035c1aa0cc06483001500a504c822010807d03c01a00c204401c0060010005), (23,0x4a01e20e906b8324150099044021c0f00380180060010005), (47,0xa083f010007d03d01d00b803c), (98,0x26c13207982d816a07603900f807403801b80d004c022), (122,0x1e20e9070035c1980c906002a0144099044021c0fa0780308110070018), (154,0x1f80c004001fc0fa07402e0104076038), (159,0x7883b01d00d005802bc15a0a705202300e002c), (212,0xf806a832417009904b01e0068018), (234,0x7403501800b005702a414808803f81e40a804f01c00c0040007), (251,0x3000fa07902781340820380168080010007), (257,0x9903cc16a07201d00d0066022), (260,0x7e83c41ba0ad05202300fa02c), (262,0x13607982d816a07602d00f807403801b80d004c02200f007002400a), (264,0x1fe0fd07883a01c20d706603241600600280134088030016808001c008), (265,0x1f00d5064826412c07802080e4052018), (267,0xf107483801ae0d506483001500a204c822010807d03c0184090018), (268,0xa20430210052009), (271,0x3141680a8052828810c084), (275,0xf907a03a01b00d706382e012e078), (291,0x3e41d00d806b835418e0b504c82200f0018), (294,0x3c41d00e607203801b00d706a83241800ad0540288132088043021010007803081700a004f01e00e006a018), (298,0x7883a01cc0e006c035c1aa0ce064831c18a0c005682a0144099044021810807d03c0184090018), (386,0x7f83f41f40f106b82ec15e07e), (409,0x7f83f41e20e8068033016005c0280134088030016808001c008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24d857682d5c14ea044b01268113c19ce04e70b468524c24a20f25020085bc42c5a10e68227c2a0c07b60a75057682dac183a08850426815240802111f06578253c0886023b04ae8113c2cde13330035804dc19560ce5008984e72089f0a83053a825441f4e13ed013e855f41259024d822582a0c07b60a75007e804b4026e0069001d809340cae05310226c1acc27d1024d822582a0c14ea03db007e804b4026e006b0140806f4085e0aed000d82dac089a11c70126832bc0a5211dd011d809e41f4e15030227810042666131d0a8a859bc0dbe09390b7884b42089f0aed05b58493c26aa0f4f079d82d0c168e067b0a408436c1879024d807e80f6c14ea0aed05b5815240a8e053f09aa830ec161e024d011d8323c23ba065f08c94113616ae0b6b03a081b54062e066f02a3843440fce06988225c0f6c14ea0aed05b58211c17c2087d02a481004223e0caf09e185a34120a08ff011d803f40886091109f88318c0502027907d3842ac277209070222c1b6c0d9a175e8221c30d4086b0741036a83f92003b0b6b04868260c10da08a30b24815240802111f09e18084c132a0cfd0826827941a360d19068a843cc2c9209ed0436821ac114608a10478844041a9e0e65020081524130603db053a83544121a0a83057682d5c2b1e001d02178256419ce13fd04b782c24161e0b4305a385bc426ba16c104a1801ac08b215050ae4804dc13b617190599410be150600fd096582f4a01eb064104868260c2c9204010109827b40c82086d04358228c114209950478833f4209a09e508808353c1cca098301ed829d4121a0a83000d8156c15da0b57007a8563c005e0afb032f804dc025a00fd008382564090e03ef067384ff429e6096f07ba85bc40857046b04a140ce6000a001b00b8805cc16d60533057580ce4118e090b04bf82744250a03ed065782a0c0c820547029f8091c12ae0387007e853b400d201370209827541e4a0741036a8137c0e1615b90359856a4062e03a3020ac2c3c1c81041384bf80efc025a0c63096180d860226096c819cc2b1415920ac700028006c02e2016f00b982dac05220641086f80ce4117608b904558210410ea08af079b84744118203db06a8828741a62110104f28413406c208b101b680fde01d200d1006e822dc116a03d3836f80e7e0d72070481b6c2b1c10820ac9043a835441a6208b9045782a0c16d60ca30b0c833bc00d20a170b0240d86159208750455822ec21fe0d53045c822bc150603db079b814cc16d60aeb03208158c0a8e0ac7086f82d5c1c120af3045a8037401fa012d009b806f4050203610467831d4062e06570aff40d86118208af042082b14158e025307d38504c0476136901638415c117d0339829982dac15d60005000d805cc02e2029103208158c15920ac7086f8085413d6016b00b3805bc07da024701b780e1c06c203390481840dc122e097904a482874198a0a7f0084800c429ca0089052182c3c162e0cd90720825dc2cce0b8f0a7982e0406da10ad04c385934102e0bd6819cc00140036017300b78059c02d60171029980854052203ed01b780d8415d60b6b03208158c048e0387056482b1c21be0a7501ed84ea40672039f0359816ac0b7205b708d28108c0e160b0f026f81d041c8204430034804dc194603c5809780ec6125603ab808982452073f0005000d805cc02de0167010a805c405220ac9056382dac0c8210df01f682bac0a660563012380e1c02d6036f01b080ce407b60a7502a382b1421d203a3072083934161e0b07057884664234a15a902dc816f4073e1673096382f242bb205af02d5808ec0bfe06bb0a8682cc41226091f04958245429ee13ed065a80e960cda154481cfc190416d60741036a8444c073e0ba5034c820ec0e7103a38b33800d40076091281cfc2dac0d3e0e7d072680e760fca1666819cc4ea407b60a75029982dac15d6064102b1823fc295608fb007e8328c236e14e1057a842dc2d86166705c781acc067205ab0488816dc0e82070a81b0c2bac052203ed029982dac0c820563012380e1c0a8e0ac905638437c00360af30720810ec062e10e9032780d82070f04f30211810140196090304a480e16019a095e8065c032c06e300d1006e8251a019708ff00658240206c30aeb057983904087a0b570299827ac16d60361081b825e4130e0a1d01b68290c147a14e481b7c16440d4605aa81b6c0ef412f20253048180db41f4e023b064782f6a06db0287013e806cc1996036389b4840ea06c30a7501ed80d8415060069009b809f4025a00fd04ae825441f4e023b06478586c129d036181ed829d415e60b57032082dac11fe14ab04838244401fa025301b08241404760fa7014080a14050e012d07cf855ec150e069c81b0c241c04a603db053a82d5c0c820b6b032f80ce40476081d07d3840ec068b02870abd40ce6120e025301ed829d42326024107d380a04050e0ca30096855ec150e109c818bc2d5c0e8206d5076e85d3a05230aeb056482b1c13d6090d04508260c10d608f104ca833f411960a7501ed8413407da09e508808353c1cca0217019c8249a042f0983054182bac1c120af304ac8390401ba00fd0a684006e16d6001b056582b441fe208eb0479822b411a61015053a80f6c1f720641057682f1c2d4600cb062e82fcc200a012f061d83084026e013b0140808ec204a0fa706d081d040daa0c7507d481c2c1f9a03170a514006e16d60345014880d1405160aed000d82dac042e174902af82fcc2c920c1105f08303c048e0c21053a80f6c183a035f850a80af4069f00dd08a740d1600360b6b04f582b1c1592053305758433c1d3a0d9b048682284130609270435823c4132a0cfd04658274414ea03db082680fb413ca110106a7839941d020339819c80cee01d200d102118101412dd033984c182434150608cb06518450c026e0959012ac378c19ce096e800dc2dac0036028b05768095405230c3904e88190421a9028b85b58232c17be06410ba4409562906001b05b58085c2e92055d02af8317404a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7410036c1b540e15001d85b582bb401ea001d0036813cc08b2045b06088152408020caf0b468108c0b4a09490382803340dbe095e822dc13cc15da00d1006e8524c080a06df0a4a8108c0e0a059b09b34116609e60aed05b58240c17c205490200832bc2d1a0423006581694049b06df0382401b601ea001d05768006c16d6024d04298222c12060c1108fb815240802111f065784f0c2d1a09770221825241422098708b9801b414860a3d08948519a00db03bd08fb8240c006e09770508808ec1822040102a48222c10a60aed05ab82dac08b20b010b3784ccc00da01a5013e84d14033a019507d3844a4215e0663015e82c3c18fe0f74822cc240c12f20fa7012980a1c04fa0e1f0036854541261) (ReplayFast.packedGroup 0 0x23bc044c11660cab0aa280a040cf6046d87d38230201eb))))
def a5 : List (Nat × Nat) := [(13,0x7883801b00d706a83241800a803e81e0090018), (14,0x3c41c00d806b83541920c005682a014409904201f40f006803081580a80500230110030008), (54,0x8003fc1f20f407403601ae078), (101,0xb605a02a0082039), (122,0x7f83e41e80f107403601ae078), (267,0x1f00d5064830015a09904282000fa07803400a4040008), (294,0x7c83d01d00d806b82e016e078), (298,0x9403e01b00d706a82d415009904401e00d003801800a4030007), (325,0x1e20d806b832414409804201e0090018), (328,0x3e01b00d706a83241800a805102140fa0780340184030008), (395,0xff07c83c41d00e607203601ae0d506802b4144078), (412,0xf107003601ae0d506483001500a204281f40b2018), (413,0x3e01b00d704c825011007802080e4052018), (418,0x2c20f1077833815005e028011805000e), (423,0x1800ac04001b008203501680a404000c), (431,0x1800ac04001f409a04101a80b4052020), (432,0x1c00b603f818008203f), (433,0x7c83c41d80d005801fc0e006f), (438,0xed60f106a83241800a804c021410007d034014007002d010006001c008), (439,0x7c83cc1b00d706a8310128054), (440,0xb605a0104072029), (450,0x1800b602000e406a029), (451,0x3e41b00d706002d015009904a0220072018), (462,0xf107203241680ac05402940e2049), (463,0x7c83d81d00d806a82e016a078), (465,0x1c80b405602a014a029), (466,0xfe07883ac1800b605802bc14c09e047010406e02e), (469,0x16c0ac03f810407e02c), (472,0x1fc0b6056010407e02c), (482,0x5001fc0c005b02b010004101c00c0058020), (489,0xf907403601ae0d505c02dc16a078), (507,0x3e41d00d806b835413007802080e4052018), (521,0x14007003541920c004c82140fe07d03000f0070030), (522,0x3541920a40508264110085), (533,0x1f00bb05682ac0f002e), (535,0x30015008003e81a008203801a80a4040005), (538,0x1fe0f907883a01b00d706a834c18a078), (545,0x7f83e41e20e806c035c1aa0c606282580f0056), (546,0x7c83dc1e20ef072035c19e0a2), (549,0x1f20f107403801b00d706a83241800a8051026410807d03c01840ac05002080e0050018), (550,0x3e41d80e807283541880a4), (551,0xf907883a01c00d806b83541920c005a02a014409904201f40f0068030815808c04101c00d0052008), (556,0x3e41e20e806c035c1aa0c906002a013208403c00e4050018), (557,0x3e41d00d806b835419209904201e00ac05402080e4052018), (566,0x2c00e0067026010007f0308170040018), (571,0x1fc0f1070030016c0b0053027813008e04001fc0fa06102e010407003701800b8040018)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d104ec80bcc1536090d07408260c15060a75046580074124e1143050a82564188e0254819cc378c12dd02f384d8817ec257d001d84368228c114209950478823cc19fa104d04f2844041a9e086b04f583994137e0a1d04e882a54119603ed048683a0421ea09830541829d41aa209d90579838240cb60e4104ac845f41c6a114305a182d1c026e01b9013e8311c025a012f02848298401e2159b08de8276c036a1491013c4006e16d60005000d8409c003a033903aa819041dbe02f30272821dc11720843045780a2c17be11c50251805cc02de016700b5805c4223e08bf029b82d5c0a4203bf01ec8233c08ee066f034c414de142208af0a30822c20a430877042181904223e08bf050882dac21ea054902b1814c40eaa08b904578128c15060b5702908305418be0c310317818b41cb600450467818440b3a08c100ca81c2c034a01bf02df801ac1c3e15150459414860eaa08b904578128c10860877076f8290c161e0b4505a4810bc2b1e170b045a813f40d7216df028fc1c2c0a0706db08744139605e6033903208006c0eaa001d081382dac000a0b4d057683a1c2112116f0272813dc18220be106d080efc09fe01710a87413fe09e600d1006e8425418660946827bc2bb416d6054907ad8167c195d04e5857682d3416d615210b4e859aa05e70005019c8190400360755076f80074204e0b6b0299858bc15d6056300b9805bc02ce016b00b88133c117202f301df80f64119e0c5f007a82c5c0d66036d888981a6205e70b6b03aa8190415d6053302b18133c117608ab0563821041592087506a8834c4220209e5082682b1423a210df046082874117208af025183b7c05e608b101b68290c14620c150618840d40c5e174502dd852b409bb16a7038540bce16d60755032082bac0a660563026782b1c10820ac9043a835441a620ac508e88437c11820a1d0457822e41506054705ab838242c2e0477045a80abc01fa1647046780b1c28ea1699030880bcc242a062e8267c2d341f6a05bd08d240ce6003a001b081382dac000a08cb08448276c06720d9b00b885d242c5e1648819cc243410da086b045182284132a08f10813833f4209a09e508808353c1d020d51046582d341306112101df843d4150603390b24835341eb613fd0a8c80fc412b214670518810ba0673098301df8232c169a090d0541821b410d609eb0299847f4234a11a70732825bc29620de300898571c124d001d800d8409c16d600050139809c404ea001d06cd805c42e92162f05f080a2c2c920b4d023c40076003602750138809cc204e0b6b0002800740eaa0641019c822e4115e0edf02518133c051611c50416810bc2b1e08b5045881ae408ee04d3836d81c2a099f08bb04558210c10820877043a835441a62110104f284134115e10ff06a983a0421ea064103aa82dac13d605330b178437c1cca0563041682304143a054701b6812d608ee08b08251c03a401a21095045b411de16ae0f0b022740ce6000a001b0813809cc04ea001d0320809b404e2026905a682bb422de0339023b811e402e6016700b580854105a048f02518214c182211f7048b83d6c22a213fd088f848c414fe04af81f8813cc28ce09488251c007406720b4d023c820b4091e08270576845bc0c82075505b582a0c08b604a305668152408020f5b08a884ff4223e0caf022180fa40b4a059f026f85b2c0e16063309f1820bc0c1615130ab2804dc23ad04a388738303c2c66081b0a864123e15da0b4d08b7819040eaa0b6b05ab83c2c052211970873815241eb60caf02d28122e0e160487836d811ee0d9a10e8823cc2bb40c820b6b0ba48300418220247060e8037426a90477857682d3422de064103aa809b404e2102705b58211c17c211db02a483d6c27fa1749088f85464141a0caf09d384f0c07e208ff048281694240a070b047d81b6c0d9a044f8148843a206730aed05a6819040eaa0b6b0299858bc07da11fd08d284ba40ac6036f0419820b409ce04f302dc8151c0b5e05ab02f681acc0d7610e9014880ce407460e4d01fec1a6407ef0ba3034b40ce629ea09028148c2d5c0c9e0696800ec2434114209830435823c4132a086d0451833f411960d51082682d3413ca110106a7844841d0202910b248353427fa042f04ac4006e000a001b00b8800741fe208eb0479822b411a6101501ed83ee41f6e16a30ae683fea003b0005000d805c402d6016f00b982dac0672001d04638226411d2099104328226c1216097f0793830e413a20aed0541810040c82168d088f8255c135a00dd09068284428ee0c47021780efc07b2075904ea832fc24ce15bc800ec0ce4000a001b00b8805ac02ce016f00b980854040e001d01fb8190407fa0877045c8210c115e0bdf08e2822c41506111f0019822fc089715d7011d8103e057a040d80d3836a207fb001d01fb8190415da040d01fe813cc08b6125104298304423ee091702008447c2d1a042304bb825240022023b090240ff615da03f7032080ff410a6088b0608847dc122e0401088f8283c00660a7f0b46825dc00d20949015e8526a07fb0aed01fb8190416d60a7501ed82a0c07fa0acd0567815240802111f065785a340886044f007e8450c025a092b048e804dc0502023b003583e9c2666166f048f40ff6150603db053a82bb407ee064106078563c22860ca30227804dc07de0ce7027385a3400d6041f0a4980ff4009a0b470a40410360c820903022c8112a07ef090d04508260c10d608f104ca821b411460cfd046585924124e0a7501ed8413413da040104f2844041a9e0e6501098563a003b0b57000e8232c10ee08b90421822bc17be11c50320843d4223e03f7045f828440476054904f6822bc11720a8301ed8232c0c820f37043a82104085e08b5035c803d4119e040d020782c042cde13330035804dc04fa0c470b0183394025e012d013c82994021a010501258365a081f08bf0457822e415060f37046084fb42c06157d045941036119e08af045c82a0c07b60f37020782b8415ba040d045b85bc408ed) (ReplayFast.packedGroup 3 0x14ee01e6148c8290c232c07da090d0436821ac114608a104ca823c411e60cfd08268279422020d4f0740843d413060af307048256422fa114305a183dd4202216de812ac366c121a098304798228c10da10f5046580fb4067609d104ec80bcc153608a104ca823c419fa104d04f2844041a9e086b04f5839940a660e810541829d41b82025504df80f9407c603cd050e8276c09ca0927050a8311c1bc60cc504b78339c12b104e5831d818d4221203ed087a82dac1c12065b08f5845f428a21165092540cee067608ca812ac21b4114608a104ca823c411e60cfd08268279422020d4f0435827ac1cca0533087a83704137e0a1d05b5815840a96))
def a6 : List (Nat × Nat) := [(13,0x1e20d806b83541920c005401f40b2018), (14,0x1f00f107003601aa0ce064830015a0a804282000f80780340118070018), (298,0x3e01e20e907003601ae0d5064830015008503e01e0090018), (328,0x4001e20eb074034015a070), (377,0x7e83e01e20d506482140f004c), (412,0x2500f805b02a00f006801c00c0052007), (413,0x1f00d806b825011007802080e4052018), (438,0x2000ff07903c41d00e406802c0144070), (507,0x8003c41de0eb0740340160070), (510,0x4001e20eb0740340160070), (518,0x9683300d805c028013408802d), (519,0x9683300fa05c028013408802d), (549,0x33015807d030814009a04402080c005a024), (551,0x2000f207883a01cc0e406802b4144070), (571,0x2000f907903c41d00e606802b4144070), (572,0x3e41e20d806b83541920c0054028814009904202000f005002400a4040018), (573,0x3e41ee0ea07303901ae0a2), (579,0x1f20f707503901ae0a2), (581,0x2000f907a03a81d00e406c035c144078), (583,0x1f20f107083601ae0d506482b414409904201e00e0018), (593,0x4001f20e8070835c13007802080e4052018), (599,0xf906a83001720b4054026412a08403401100800300148030010005), (602,0x8003e41e40f107403981a00a204c01c0058018), (615,0x2000e106b83541a00c704c82140c0018), (617,0x8003e41e80e807383601ae078), (622,0x8003e41ec0e806c01f40f0075), (626,0x10007f83f41f00f107483601aa0c906002b41500a204c824811408503e01c0070018), (635,0x3e41e20e106e83601ae0d5064826410e018), (639,0x8003e41d00e106b835419209903c0104072029), (641,0x3e41ee0f207503901ae0a2), (655,0x4001f20f407903a81d00e406c035c144078), (656,0x1fa0f807883ac1b40d806a83241800ad054021410007803400e0040018), (667,0x2b015009803e81a009a04101c0060010005), (669,0x37715f414405f025810808203d016808803c01c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x215024780954122e090304c28304423ee0a7f0507836d41eb613fd025740956104e064103aa8095409fe045880dcc190416d6121d023c82f82031f002f0320800740eaa001b05b5800140a660aeb02b18063c117208af04668128c0bde06ad07b281c2c0dbe05b7027d80fcc0b65018f80178190416d60aeb02998158c003a0755000d80014099e11fd0123813cc031d002f800e8409c00360b6b000282764121a08a104c1821ac11e2099504368228c19fa08cb03a8817bc23c20a8306a8829d421ea104d05a6809cc13ca06330880818341a9e112104ed83a040372164906a684ff40a760959009b800bc17a6028b80b885d22037305ef05a6818cc259a02150a354007600360b6b0002800740c82038700dc822b410ee08b90421822bc1e6e08c7014582f7c119a10f50541805cc02e2054907a3831d40d5a0563076f8233c1812070b029880f3401d206df036d843a4116e112f02908044c11660cbd0097406e6070e001d03208006c16d6000500dc823ac113208e904c88242c12fe09d30793830e415060c7503a581ab41b6a1519050584d842e9209d5076f81c2c09ce04f3026f805bc02e206db04ab851dc12da055300898426c1e42031680dcc2bb4070e001d03208006c16d60005021d83fc4120609850608847dc18ea074b0356836d40a9204010ba48282c130e0edf03858139c09be13c300b78059c02e206db04a48257c21d2112f0290824c4245a0e8f0b37806e420620978821dc0e1c003a0641000d800140876021501038110c08b604588221c00140036001d01c3810ec040e017100b7805cc14ea064105b5815541506056901f280f8c079a0edf0221831d40d5a0db506d08471c0e1604e702a481b6c12ba13c305e9823e410e608a9088f826d4225e10e90508839f4208e0c468221c190416d60da304ee81524080204430657415a6000a001b000e80e1c0876017300b78155415060207010a805c402d60167053a8095411ee115f07db409560aaa0a83053a82bb40c820b6b02b4831d40e9606ad076f836d40e1604e7026f81b6c225e058d012a84f0c21d205210ab3848b4025e013700de801a424f6058f020084d740aa60dc90b3782c2413e212d108bf8369c07d2147e82c7c3f1c18390255832081d2c1b6a04e7057682dac0a920559012a83074083a135482c6c2a0c16d60da108e3825740a920bd309e1804dc21d2012f02908559a0ad30a8305768190416d608710453821bc114a08f504cb8368c1a3a09ed02a481004223e104d065785a34136609e502218256c220209dd06a7839941422146702a980044025e042300898137c12e10555853a82bb40c820b6b04238234c17c2087d08ed8243c0a920401088f831d40e9606ad09e18241412220edf06da81c2c142203cd026f81b6c225e10e90290823f422ce0a7b0b04859bc120d052185a9819b40d3d043b853a82bb40c820b6b090e8489c1f860c0105f08368c184216bf061d8152c048e0a83063a81d2c0d5a0c1d06d0836d40e1600dd01e68094c09be06e109f68456c17ba0c3d008982d4c2662069681c3c00740c82001b05b5800140a660aeb08658158c070e08b904578231c119a021507a381ab404aa0c09038580fcc01d206df027d40e1e003a064105b582bac0a66056302a38432c02e2017305658006c000a03ed012380e1c031e090b04bf8274c12ae0a8303a5809541dbe01c700e482094256e0317823b82492031f03ed032082dac15d6053302b18151c2196017100b3805bc02e60ac9056382b2c21be0005010a80dbc04aa09850487852dc12b60a7505418063c07ca03e301e6811dc13ba0929007a83314006206b306238599c2915018f868e8413413ca0ac7043782b24114a0d5104c28243c15060b6b032082b2c21be09c10a5b8265c11ea0aeb02998158c0a8e1143049482bcc1c820e35021d804dc03720c47087480c5c025a012f05308193c13ba0a89008b8449429b60e0b00c7842b41365025583a581ab4208601e582db81c2a003b001b05b58001411e6090d04508260c10d608f104ca821b411460cfd04658274414ea0a8308268279422020d4f0740800742c920d4d02008084c03ca1749088f805bc02e2020704d8828440a42055301e6809520aa701370677801ac0aa30a23029ec4ccc26b9053b84c18095604aa012e8290c152416d608f30451821b421ea056304658100413b209db039e844dc186a058f02ca8165c0b320f0505a182d1c1eea0f0d08f48457203cb000504868260c1196001d0b248100404260b6b0436821ac114608a104ca823c411e60cfd08268279422020d4f06a6854640a920e81087a82a0c13a20a75000d827640c6a063b0017804dc04fa01e501f280f8c079a026f01358276c2212033b0290836ec18521153010382c5c186a059b08bf41486034a09b105088311c032a0a21032e812ae289a0942819dc44b4137d01e5831d818d40802054900028274413060a7504ec823cc025e16ab012a8276c0e7a110909f0845740d1a068708b08444c0cea11530647844ac2d7e01e5013c4084e042608ca812ac23cc1146086d087a8260c19ca011304a18399c12dd001d8002823cc1146086d087a8274411960983000d8276416d60533012a8437c2186056300b3805ac02e2021502a384b1c255a0b0f058b844bc1c82001d01f280f8c0d2d001d846582764255a090d04c1823cc1146086d087a80fb40676086b04508265411e20cfd08268279422020d4f07408274414ea0521000e843a4124e043f08a18256204ab000504868260c11e608a30436843d4119603ed019d82744003609d905b5818d41b36063b012a805ac042a12ad0897843a40a4203e501f180f3413b612bd0a2882c5c1c9a12e30255845f20a430533046580fb42086058f04868260c11e608a30436843d4067609d1017982a6c114209950478833f4209a09e508808353c10d609eb073283a0415060a7506a881484124e1143050a8256419ce06bf04b7838e41bc60c8f02fd804dc034a027d062380674025a1423013c828640a75) (ReplayFast.packedGroup 2 0x755032083b7c031e01b9043b822e4108608af05ef82334094610f504f6815240bde06ad02b183d940e160531036f81b6c21d204fb08978148418f6122d038883724207101b980c780074005e0755000d82dac037211e10743813dc1b4501b9857680074169a018f0017819040eaa1027000d8001404e60271013a806e402e6016700b5805c4105a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9e508808353c1d0208cb010b8249c13d60e65087a8260c15061143065182564026e006906f181104005f096f072080076161e11a6800dc2dac000a001b000e8409c005e) (ReplayFast.packedGroup 0 0x31f))))
def a7 : List (Nat × Nat) := [(13,0xf106c035c1aa0c906002a00b2018), (14,0x3541920b704c823410a018), (23,0x1f00d5064829013208804281e006c018), (199,0xe040f806a83241800a8051024811408504001f40f006802100e0052022010006002400a), (242,0x10007c83d01d00d806b834c18e078), (265,0xf806a832412c07802080e4052018), (325,0xe806c035c1a00c9051021c0d2059), (413,0x7f83e01e20d7068021c0f004e), (597,0xff07e83e01e20ec06801e00e002e), (656,0x4001e20ec07583a01a00af), (670,0x35c192099047021c052027), (680,0x35c19209904380a404e00f), (711,0x2500b605a02b815008604201a0052008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x104d04f2844041a9e0e8106cd8260c15060d4d04ec82564070e09270019801a4019201370b24818ec1c1a096f035f80fbc0c6a10f504a1848b41442010f0024826fc0266166f00818367428a204b9006381294225d008f84ec8243410da086b045182284132a08f10479833f4209a09e508808353c1d0209830541800dc17a601370044804c4124e0a0f007c845ec21360c47004381974011e04aa8098c276411e60b57032d83e8c22a6144d04df826c412860a1107fa403ce1b3609d904c18274414ea090d0b248084c10da086b045182284132a08f10479833f4209a09e508808353c1a9a0e81087a82a0c1196023f00798276c026203ef0a3c825bc0226032900978402c026e1369079c801a41b4e133300198250c124e0aff09c682d0c246d013184c18274414ea086d04358228c114209950478823cc19fa104d04f2844041a9e0d4d048683a0421ea0d51054182dac026100f386cd82764130609d1053a8243410da086b045182284132a08f10479833f4209a09e508808353c1d020d510541845c4062e0959035f830a413620a9b050880e1c124e00330034804dc04fa0c470096804bc04f20a630079808bc27a90387832d8141428a1031786cd82764121a086d04358228c114209950478823cc19fa104d04f2844041a9e0e8104c182a0c22860bd30493804dc0cb6012d028485142047f0d9b04c18274414ea090d0b248084c10da086b045182284132a08f10479833f4209a09e508808353c1a9a0e81087a83544150608cb05b581cf413b6023f0a3c804c612b2114305e98511c124e0137009885bbc05e70afb04d8408fe0e7a09db034581a3c1b36090d04c18084c10da086b045182284132a08f10479833f4209a09e508808353c1d0210f505418232c12de01130097804dc1e720bd300348369c1e1e133304ac800cc128603ef049382bfc0a0a138d09ec848da0233098304e8829d4121a02130436821ac114608a104ca823c411e60cfd08268279422020d4f0740843d41aa20a83046582dac07b6011902ae848fc244e053504df85afc1362023b0508809e40502028506c1832ac025a1517050f82a242c1902138465803440426018f81ff825ba0233063b06cd818d413a2098301ed829d4121a086d04358228c114209950478823cc19fa104d04f2844041a9e0e81087a82a0c1196042f0ac782564124e03ef0a2782d5c12de16f104a182bfc047e1713087481aa4031e09db008980ca41956100b014084da4023212010aa283dd4246d018f84a1819dc031d023f84e8821b410d608a304508265411e208f3067e8413413ca110106a783a0415ca133309b883ce413620217813e855d2031f094305ab80fbc0c76063504e88260c07b60a7504798228c10da10f505b584804235a171309598147421d20cab035480a0402320f7500b0c542c1665011984e883f240b26052902d6826c404820a9b013c400be000a08a304508265411e208f3067e8413413ca110106a7821b421ea0983048682a0c1196086b000d8272c16d609eb0562814cc07da0e65001782d3423fa166b09768469c01d200230a58825bc124e011904ec8040402c20f930b17805c4040e14dd0b578314a02c300050465847f41306090d007482d34234e053304798228c10da10f501f6859ac29620927008082284132a08f1067e8413413ca110106a7821ac13d60e6504b7801341d020a8305b58366c1e72013700b08314c0e8a16af064a8276a02c3098304868232c23fa00e90139809d4031d011983a884baa005f000504368228c114209950478823cc19fa104d04f2844041a9e086b04f583994119603ed029982b1421ea0983000d8272c121a0b6b04e88081c03fe01f508638158429f6063500b0843dc023209d90017803a401a200dd0635825bc12b206bf00dcc3f2419ba0f748017c274413b202f3054d814cc119603ed08218366c0c6a0983053a821b4114608a104ca823c411e60cfd08268279422020d4f0435827ac1cca090d074082a0c16d6002f00dc8085c07c603cd04ed819d422e204e5049382854188e0a1b04a182d4c257a06a705db8371c0e6e0f83028c84202042f027d009b8274413b202f3054d818d413060a7501f6814cc19fa104d04f2821b410d608a3045083544132a08f10479804c4025a027904ed8323c23760ef5035f844bc12b200ff0a28406e613a20cfd08268279410da086b0451822841aa2099504788260c11e60753039e804c413b5002f84368228c114209950478823cc19fa104d04f2844041a9e086b04f58399421ea08cb04868378c006a002e8098c2a6c14ea0137013e804bc025a0279008b82a24273500358486821b410d608a304508265411e208f3067e8413413ca110106a783a0400d20e35001a8249a02330d9b04c18274414ea086d045182284132a08f10479833f4209a09e508808353c10d609eb0732814cc121a0e81087a82a0c11960b6b01ed8085c124e010100c7803a401a202130635825bc004603fb058482c3c162e0e41001a8046413b601b9039e80c5a0233098304938040413a203db053a821b4114608a104ca823c411e60cfd08268279422020d4f0435827ac1cca0ac5048683a041aa20a83008c801bc1af20137013e828640262010d0118828b404f10231811f808c42249011984c18249c0202086d045182284132a08f10479833f4209a09e508808353c10d609eb073282a0c0096005304a183cf40cf61201008c846e402620139066c842a4136101b98493821b4114608a104ca823c411e60cfd08268279422020d4f0435827ac1cca0ac5048683a040372006f06bc80224144a0a1b066c80204128609b1033080ac425c1031784c18249c020209d101ed8366c14ea086d045182284132a08f10479833f4209a09e508808353c10d609eb073282b14121a0e81054182dac0ec606850347806e400de0d79009b80224144a0a1b009883364010e09430b55826c42c160255823a8125a0373004b002983db41285018f8486821b410d608a304508265411e208f3067e84134031d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20700ff807d4023209d904c1829d4121a02130740843d4150608cb05b5818d41b36063b007980f9407c603cd01378276c22e2008f04ac80fbc0d7e147901c3830a4124e12310915800cc00d2008906238031c16a612e109f184af40cba0b4305a38510c0102008505998040c094205190ba04031e121a086d04358228c114209950478823cc19fa) (ReplayFast.packedGroup 1 0x103002f0b24821b410d608a304508265411e208f3067e8413413ca110106a78353413a2))))
def a8 : List (Nat × Nat) := [(23,0x1f00f106c03541920c005402140b2018), (26,0x12807c02a014a08503c01a0070030), (64,0xf807883a41c00d806a83241800a803c01640ae018), (140,0xf807883801b00d5064830015008703e81e00bc05702a0120030005), (176,0x3c41b40d005d02b414009e0490238114088), (199,0x1f009904b821c0f0036), (220,0x3f41e80d806a83101700b705a828413209404902280a8034), (265,0xf806a832410e07802080e4052018), (267,0x94838010007d030817809a020), (280,0xddc57d05101f40c205d02100e804401e), (298,0x7702f81760b0057823805c02b), (377,0xf805682340f004c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14790571836741e5e0ae104b7815840a6a059d02ca8545c2a4601a506d38250c2a7e12008063c2844137e090d04c18084c10da086b045182284132a08f10479833f4209a09e508808353c1d0210f506a882a0c1196095908be82f4c0b3e13630aac402be1196137504df8478413b20b4d04868260c2c9202130436821ac114608a104ca823c411e60cfd08268279422020d4f06a683a0421ea0b6b005784e4428f20d9d079782b8412de16f104a1856dc27c500af854882844121a086d04358228c114209950478823cc19fa104d04f2844041a9e0e8104c182a0c12b204f905e98311c144209430a9f85c1a01030d9b0002800441196008f08f082764169a090d04c1800bc2c9202130436821ac114608a104ca823c411e60cfd08268279422020d4f06a6843d41506001b05b58020414620a290063808fc12b2117d007e80fc42a5e01c70114808b4015d023f8040828c41b3608cb08f082764121a09830b248084c10da086b045182284132a08f10479833f4209a09e508808353c1a9a0e81087a8272c16d613910a3c82b8c1b3a0f2f02b084dc41362023f0a308249a047f096f057080fe41b3611e104ec82d34121a086d04358228c114209950478823cc19fa104d04f2844041a9e0e81087a8260c15060b6b05ab82c74047e025704ed80ca41c560943071f855740cf60c5303168179c27b5025785b5823cc1146086d087a82d3416ae0b1d04d8814d407de0a3f0514818ec1b36063508f082764114209950478833f4209a09e508808353c121a07450629818b41e2605f302ce816542a46153d0b8b8250a047f090d0436821ac114608a104ca823c411e60cfd08268279422020d4f07408260c15060037007e82f4c2d42013704a1840742b6e01e380898276a015f090d04c1859240426086d04358228c114209950478823cc19fa104d04f2844041a9e0d4d0740843d41aa20a8304658256422fa0037007e82f4c07e2152f009b802cc28ce0ab10631802bc0a6a16830545815840a9e05430aac826fa018f0005000d800bc0022008f00408366c119611e104ec82d34121a09830b248084c10da086b045182284132a08f10479833f4209a09e508808353c1d0210f504e582dac03c601e1006384e4428f20f2f01fc82b8412de01198a298250c27c6155d0adb8314c01e30e1504ed4031e1462090d04c1859240426086d04358228c114209950478823cc19fa104d04f2844041a9e0d4d0740843d41aa20a8304658256422fa0037007e82f4c07e2013700598519c18c600af029a82a2c0ac2137f02a18095c137d008186cd8232c23c209d905a682434130616490109821b410d608a304508265411e208f3067e8413413ca110106a7835341d0210f504e582dac2b1e042f04938256416ae13910a3c82b8c1b3a0f2f01fc82b8412de0561058e85bc41286155b0aae8276c18a6062d0130816840101008f80028232c00220b4d04868260c005e16490109821b410d608a304508265411e208f3067e8413413ca110106a7835341d0210f506a882a0c003609cb05b5809cc04d20271013a809b4040e01ff004081574247e122709ff814d4137e09b104ac845f41422003701f8836241aba0d57050f80674025a018908a44020611960b4d04868260c2c9202130436821ac114608a104ca823c411e60cfd08268279422020d4f06a6843d416d6063506cd818ec010209d903a8817bc0c66008f01f784e4428f206bf02d682b8c1b3a0f2f01fc82dcc26e2103904d881a440cb606930508852641639008f84ec821b410d608a304508265411e208f3067e8413413ca110106a783534121a0e81087a8260c15060b6b04ac8450c17a614470493804dc0cb6012d028484d920103063b06cd818d411960b4d04868260c2c9202130436821ac114608a104ca823c411e60cfd08268279422020d4f06a683a0421ea0a8304e582dac2b1e042f04938256416ae03ef09c8851e415c60d9d079780fe415c2096f09b882c742de2094300408040c13b50087808980ca42a9100818b7184f3c1ee613d102f3854e2002300050436821ac114608a104ca823c411e60cfd08268279422020d4f0017835342c92090d0740843d413060a8304658006c13960b6b04e8829d4040e01ff00fa8046413b2008102ae848fc244e0c01029a826fc2d7e09b102a782b8c1422001101f280f8c079a09db011f832fc124e094300198098c1442105d058b83f5a0023086d04358228c114209950478823cc19fa104d04f2844041a9e0d4d04658489c13620a110b24843d416d60c0105728153c0a9a123f0b5f8491c023209d904c18274414ea090d010983a041506008f000880fbc27fe1479058b8031c12de09db008980ca428e500118436821ac114608a104ca823c411e60cfd08268279422020d4f06a68232c244e09b105088592421ea0b6b060082b940a9e054d091f85afc137e055d029a814c4248e098304e8829d4121a021307408354415060959001b8511c04de09db00a98250c16a6141b0ac8840cc143e027d000780044224a151f008684b7c161e0b4305a380c5c01e2013901d68249c010e0a8f01d040c5e16a6065b0b89843a42886133c813ec29d41ac20d57013c804b425be13ac8137c2844121a086d04358228c114209950478823cc19fa104d04f2844041a9e0e8104c182a0c0e7a023f0493844d4269e0cbf04a1408fe0e7a09bf05ab8196c04c6069f0098c19dc1285008f8436821ac114608a104ca823c411e60cfd08268279422020d4f06a68232c244e09b105088592421ea0b6b060082b940a9e054d091f826fc0aba053509238243413060213074082a0c011e03ef09ff851e4162e0b4304b78031c27ba09db04a18040e022603290079c55242a8900c7858b826fc1146086d047981cf404c60943033b81a7c2a76144b08974023e10da086b045182284132a08f10479833f4209a09e508808353c1a9a1649048683a0421ea098305418232c16d6095908a182f4c288e14670493804dc002216ef05878547a01030005000d802041395) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c789b48044c065200c7870a8402a0103063b06cd80014002208cb00478478413b20b4d04868260c005e16490109821b410d608a304508265411e208f3067e8413413ca110106a7835341d0210f506a88006c16d6008101df85abc13b60c53083d818b426ea0619030d8181c136205f10abc826fc16660a11054882954015e0a2909bf8031c2722) (ReplayFast.packedGroup 0 0x8b6015e155d0aa28276c18a6))))
def a9 : List (Nat × Nat) := [(8,0x1f00f107003601aa0c906002a00b2018), (64,0x3e01e20e906c03541920c00540164090018), (67,0xfe07883bc18008003f81780ae04101c00dc060020), (71,0x1f00f106c03541920c005401840b2018), (87,0x3fc1f00f107083601ac0d506483001720a804f02100f00680300134040018), (99,0xfe070837c18008003f81d80dc04101f00e0060020), (120,0x1fc0f8070837c0f005f), (121,0x7f03c41800b605802bc14c09e04702000fe07602f010407c03801b80c005c020), (129,0x3f81e20c005b02c015e0a604f023810007f02f015c08203801b80c005c020), (140,0x1f00f107483841b00d0064830016c0a8053028013c099049023811408804381e00ec068030017c08203801b80a402c008), (152,0x1fe0f807883bc0f002e), (227,0x1fc0f107783841be0c004001fc0ae04101c00dc060020), (241,0x1fc0f803c010407e037), (278,0x1f00f107483841b00d606a83401920c005c82d81600af054029814009e04c823810808003c01a00c0057026810407003701800b8040018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacb05b581d54011e11d1045c82bac0c82022d061883054206a062d0466822fc033e0e090619822c409ae02bd045b837b4034a11b480cfc22fc119a0ac7056482b14159611d1045c81d540c820b6b0575814cc0ac608b501208084c033e0a31012b80694032a02bd0022822c204af08af054182b1c15920ac505658474415d611b5086d801a4198a08b7045985b0c116212990579843ec2cea06dd02d181c2a048308af054182d5c16a608b1093f800c40481019f8466822e4116a00fd045f822ec11560acb0563821041592087506a8834c4220209e5045782a0c158a11d105b58450c025a08b1009b806ac07160b5705798011400d2006b071a858d42bfe019f01bf800e400a20303032b82afc24a9022d85b581d54011e08bb045582b2c158e08410564821d41aa20d31088082794209a10ff06a9822e4115e0a830562847440c820aeb02998158c161e022d070481ae41b7208b1071c811040bde05ed003482334117e024180448575a045b0755032082dac116a022d068e81ab41eca023f83858134409f5022d85a482d14162e0b090521822e4115e0a830420803f4042611430096822c4026e01bd08da8436c00d608b704598014c19ae0f6d059983c44119e06050304843ec1182141305cd85e8a042703bf01ec8233c0d320675008cc19bc21f5008f81f682d341d0e166b08d3853ac18a5002f804082bac00220533074e805c402ce0173000d80014040e02150462800bc09e611fc8040c2bac00220533074e805c402ce0173032082dac0ac60ac505658006c000a008f04638242c12fe09c901f680804010204f300688037418d6096d04ab82c3c162e0b47035c83904181211bb038283f240b56043f036e81b3c21ca164b08748208c1042066b02ff802be0c9a103a8040c25fc12160a8304638190416d60aeb02998158c1d3a00af052182c3c1c82008104ab8382409ce06b9061981104124a0c0903ac801a429a609d28040c25fc12160a830a7682ef4010100af848582a0c118e03ed09428272415d60ac505658469c084a096d0985800942b7214e302a08286c2be1008181f68190416d60aeb02998158c1d3a0acb058b802bc010209d28057c2c5c1486097f05628190416d600fd00968104c07b2075904ea81a640cea11e68047c2bac00220533074e805c402ce0173032082dac0ac60ac505658006c000a0207010a82424118a097d01f6800bc09e600d1006e831ac12d60955058782d1c0d720e410604846ec0e0a0fc902d5810fc139a024102ff81b740d9e10e50b25843a40ace08190326842b2005f097d053a82424150608c5032082dac15d6053302b18023c161e002f07208255408820439027381ae400d20923061983024026e03e5065182732011f08c501f68242415d60ac505658469c084a096b0a7f80084252614e30a7c82cec143609b9049e81504196a0f3c8017c0fb40c820b6b0575814cc0ac60e9d056582c3c162e0e410017827340103074b03568410c0e160fc905db82e74225e164b041185a3a005f097d053a80f6c29f90011800d82dac000a08f3048682284139609830435823c4132a086d0451833f4119610f508268279422020d4f0740800bc2c920d4d010980044169a008f08f082764010200af0518828a4147e0a6905368046427fe13910a3c8059c02d601710571836741e5e03f90570825bc0ac6052904d8808b413b601130194838ac1286153f0aa284da40cf60ee304df408b6169a0b6b03a284dd404ae0c53012f826fa023300af051880204000a001104658023c23c209d905a6824341306002f0b248084c10da086b045182284132a08f10479833f4209a09e508808353c1a9a0e81087a8256422fa0037007e8046402d60171011f4046607e20a3f05188478413b20b4d0436821ac114608a104ca823c411e60cfd08268279422020d4f06a68592421ea0d5104c182dac0aba123f0913814d40b3e09bf04d8835741aae062d0a8b81d142d5e137f0b7f8276a015f00810002800441196008f08f082764169a090d04c1800bc2c9202130436821ac114608a104ca823c411e60cfd08268279422020d4f0740843d41506001b04e582dac023203ef09ff84e4428f2140700b882b8c1b3a0f2f01fc82b8412de05630b78814a4128609b105a9802bc13b6154501df8044c06521369033d8402c04ba09be808cc232c169a090d04c1859240426086d04358228c114209950478823cc19fa104d04f2844041a9e0d4d0740843d41506095908be800dc01fa03f1008c805c4085e0bd30b5784d1420f609b0808cc0fc4169a086d04358228c114209950478823cc19fa104d04f2844041a9e0d4d087a8260c0aba1227029a8167c1362062d050885abc24d500818002800441196008f08f082764169a090d04c1800bc2c9202130436821ac114608a104ca823c411e60cfd08268279422020d4f0740843d4003609cb06cd8020402de016700b5808b414620a290534829b4047e13910a3c836741e5e03f90570825bc0232025704ed8044c06520e2b04a182d4c2a8a1369033d83b84137d025788f082764169a0cfd08268279410da086b0451822841aa208f1047982dac0e8a13750af78314c0c5a09bf04d88181c0be2106f00f0c06242a521516808cc001412de0d9b05a68243410da086b045182284132a08f10479833f4209a09e508808353c1d0210f504c182dac03c20118811fc21b410d608a304508265411e208f3067e8413413ca110106a783534121a0e8104c182a0c1196095908be80fc428cd022d86cd8232c23c209d905a682434130616490109821b410d608a304508265411e208f3067e8413413ca110106a7835341d020a8305b5808b4077e16af04ed8314c20f6061904d882844015e140701f780fc428ce09588116c366c119611e104ec82d34121a09830b248084c10da086b045182284132a08f10479833f4209a09e508808353c1a9a0e81087a82a0c13960b6b0ac7810bc124e095905ab80fbc272214790a03836741e5e03f90570825bc1f2a16f104d8808b41285) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3cd034b824440c96110c8120c2c5c161e0a3b0513808b4037a157b034f81a640cb6125a8116c484419aa00ff0958823ea033f0a3b051c8020614ea03db011d803f42a02012c8017c00440c82001b05b5800140a660aeb074e805cc02de016b00b8802040eaa002f0047822e4115e08c501008067c042700e9006e830cc1169019f856382b24158a) (ReplayFast.packedGroup 1 0x241857683a740a62064105b583004000a0be108ed82424213e08ff091f8153c22e601f500cf8243c0e9606ad03858090407c6))))
def a10 : List (Nat × Nat) := [(8,0xf807883601aa0c906002a00b2018), (23,0xf106c03541920c005402140b2018), (64,0x38018007d03081780a004d02080e006a030), (71,0x4001f20e106b03541a00c904c82140c0018), (87,0x7c83c41dc0eb0680334160070), (140,0xff07883bc1ac0ce063826010c018), (207,0x1c00c003e81840bc04d02080e006a009), (240,0x6703300fa05e02d814009e04d023011001c00c), (265,0x4001f20e806a832413007802080e4052018), (278,0x2800fd07883001500a4046020008203801a80a0040009), (287,0x8003e41e80e806c03001720b405402600f0038), (288,0x3e41e20e006c03581aa0c906002d01600a80510284132084030816409004101c00a0040009)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5304e780cb4070d0241832082dac24ca04df0576830040a9e054d091f82b441d3a053104848241c1202090f03a581c2c065e03f301c38244416a603cd09f6823f2020b0a7501ed803f4020a0a830aaa804b403ea008108ee800dc266e0d5705ab8312a020b16bf08ed82424213e09070508807d4020a0a4501204116e14ea0005061f82f84184201f5054180204047a0da305ab82d4c0e960db50607830f409be003105ee809ae20b6010f0117c04dc213500f38032829d415da0011074e814d40a62064105b58300418aa002f000d8001416120b1705a1808bc03ea026b047f82f1c183a094f0541848fc0a9a054f057282b8c15360951022c8256c0e9606ad06da81c2c09be022d04a382574065e03cd09f68044c01e61564822cc253c15360bc7053a80f6c0476150d013c8244c0502026f03a0810fe2e9e06a3036581c2a04df03db053a804bc2d56095104ae8544c27da01130b8981254128e04df088a8132a04d7001b0008800bc00ca022f00fa807fc16860b17058482bb41d3a053502988190416d60c01062a80014047a0ad1056682b3c247e054d02a782b9415c616bf013783c1c08b6043f022c80f9407c603cd013581a5c0d320ba3087481a8c0e1606cb07ce8471c0cb6065d050884be4125504a580d38466a08b30b6b032082bb41d3a0c550298814d416120b1705a182b44247e0c0102a68153c15ca0ae3021f82a0c159e0acd025281164095f04df03808123e0b4a0422822cc2bb40c820c55091f85afc16d60c0105728153c0a9a0acf056682b4416860b17058782c2414ea0e9d029881164091e06ad06da81c2c083a04af019580984176e144302d683dd4191e02790140804bc19aa15670089851ba095f0a7504b980cbc04c20bb702d68323c04f2028100968335428f9048f853a82704091e13ed04ee411660c820aed05b5830040a9a0ad1058b83a740a62045901168316208b30641057682dac18020ae502a781534247e0acf056682b44162e0b09074e814c404ae09c104b88284404c6045904a24129615060aed0320831542d7e0a75074e814d416d6074103a58277404ae0d1d04e0821bc114a08f504cb84fb4006e0a1108268354413ca048f026f8108c07e20d5706b083624025a12df013c8287c01f700fb089d4123e128a09dd0081825c2087f0a83053a826cc0e9606ad06da81c2c09be022d04b2826d4079a0113021f804ba08b70a83056882d0c162e0b09053a80f6c01fa0081009684774006e043f022d811e609be169a822dc1d0415060acf056682b44162e0b0904b285a84126e0459833b83dcc0d3e120105d483dd42266110d08748441c088706a30904410fe075a09a708ee826d427da0937021f8137c084603f102d284cdc0e0a17130220c1b3c21d1043f849b826d412ca043b8989838fa04df0b170584829d423b6109f0483828440482090f03a581ab41b6a070b026f810741202022d0197824440dd203cd00a982edc288608fd02d683dd424020c8f09898099e076602788120c29d407b6023b0040809e414560a8709d480a14050e0f9f0abd81a72047b0a7505f0830841506008106d181d2c0d5a0db503858137c173a0bdd087e80cbc047a108b089380f8c22b5023d8541829d41b4203cd00898456c2746100a8040c2a6c0101022f85a382c5c15da0e9d029a814c40c820b6b060083154000a09090473830fc182609ab04aa854ac1506054d050883c1c020a09cd03a581ab41b6a070b026f808b4139e03cd04b58273c0226032d04d58242415060a11008282734006e0b170587829d4022e147300cf408b60e9606d9036580982033f0909054182f4c228601370b778248a022f074b04d58239c1212026701298580c139e00710886848d40c9605208082c2a5414ea03db007e808ec025a01ab01408580419dd0065853a82bb400220e9d02988190416d60c01062a800bc003600050513828ec201e011708b7809f403ea022d05058281c0432114d0566848fc0a9a054f0a8f8499407e2059f02d28137c020a019f01208095c00ca074b038580e8407e6038708e381ba416ae0b5301e684ae4176a1567009e806f40e56026f099281974045e023d089e83f0422b213408082c190416d61265026f82bb41802054f02a6848fc18aa114d080783a740a62094b04418212c11b6095104a38041412b6074b038580e8407e6038708e38104e16a603cd09f6824b2020b0a3b0513829d407b6023b0ad0809e404de028100888042c242201050634409060022064105b58006c005e011708078001404fa01f501168086424ca04df057683a742a3e05a502cf80fa41802054d091f82b3418aa0a0b08a6845bc14ea053101208095c0e96070b01d080e1c16ae03f308e381ba4176a0727007f81434079a072b059582cc4268e065d08ac40fce0e960be508868192c0e5503a1836c80cac238d022d813e8403c14ea0aed074e814c40c820b6b06008315417c211db084f823fc247e054f0a8f8499422e6019f02cf8169409be090f048081d2c0e16032f01c382c4416ae022d01f180f341222038b890184432045b08fb051d8289c045a125b0912806f42d72157b073e40e1e15da0b6b06008153426da0261032d80c5e176a072a813ec2424187e0a0b0a8f80fa42a550241800d80044005e01170807828ec14ea0aed03208315416d603db007e84d542422151f009b80fa42472019f00fa824241416152a808bc403c14760a2f053a82bb41d3a053502988190416d60c01062a80014161e0b1705a182d1c04820a0b010c84534159a0acf091f815342a5601ff00fa809f404ae03db011d8067c2a1a026f013c84ef41106084b046d8244c0502028506828353424220195069e8353c020e0105015780afc18920e2705eb8045c20be1662813ec2d1c16860b17080781d2c0d5a0db503858137c083a1457019780984176e06cb02d68471c191e011301e6809be14760a39053a8309c04f102618897843a4242606e8812bc34741382086f0452823d4132e104d08ab8445a04830b170807829d40481) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1337084d4147604ae09290a5782514006e105c8284c2a0c0c820b6b060081534247e0acd056883a740a6a0531062a8452c266e114d012b80e8407e606e905da81cac0e4e065d007f8143422b20b2b027fc2cc4268d03e583208315416d6074b01f28546c04ad04e5832082dac24ca04df0576830040a9a1247091f82b3415a2116f053a83a740a6a053109b682c74142e03e50385813dc09f2038704ee80f3409c904f9819580cbc12e504e585418139209ef06cb0ba740f9615060a75074e814d416d6074103a580f9409cb025704ee825c4006e011306ab804ba0973064105b58499409be0aed06008153415a20e9d029a814c418aa09ab0a95825ac139a0037050881d2c1ac600710385848d407e6) (ReplayFast.packedGroup 0 0x14760a3a03f30ab38471c1256))))
def a11 : List (Nat × Nat) := [(50,0x7883801b00d506483001680a804c81840b204802080e0030009), (64,0x1c00c003e81840bc04d02080e006a030), (121,0x7883801b00d506483001680a805082640c20590240104070018), (125,0x6ee2be82880c205d026810808203d01d00d404401e), (130,0x3c41d00e006b03541a00ce06603001500a004c823811008704201f40c2059024011808804101c00d4028008), (139,0xfd07c83dc1e20e807203801ac0d006602d8150080030817c0b205602781100700300120080018008), (207,0x7e83c41ac0c00540290118080034015808203801a8080010005), (278,0xff07e83e41ee0f107403981c80d606802d81600a2), (279,0x94830008203e01c00d405a020), (286,0x3e41e20e807003601ac0d5068033018e0c005802a013208604201e00c205e02b8104070035), (288,0x1f20f407883701b00d606a83241800a8050026410e08403e01e00c204802080e0050018), (299,0x7e03981b00d606a834019c0c9051024811408803e015c090004), (304,0x2000fd07b83c81e20e807303901ac0d005b02c0144076), (307,0xbf838010006102f01700a0020), (309,0x6002a008203801b80d405e02d0148090040008), (311,0x2800fe07c83c41c80ce06002d01600ad053028813209604701f40c204602080e0068030), (318,0x7883601ac0d506483001680a8050026410805602400e0030009), (395,0x8003f41ee0f407983b01b807c), (451,0x2000fd07b83d01e20e807203701ac0d506482d81600a2050026410e08403e01d8090018), (453,0x2000ff07e83e41ee0f10740390144070), (464,0x1f20f704201dc0ae004), (498,0x2020f907883981b00d606a83381920c005b028812408a04402100f806102b812008203801a80a4028008), (505,0x7f83f41f20f707a03c41cc0e406e028810e07c), (521,0x7883381800b405881fc0c204f0230104070034), (541,0xbf03f81800b605802bc14c09e04702000fe057027810406e02e), (543,0x2000ff07c83c41d00e607203601aa0d005802b4144078), (544,0x3e41ee0ea073039016e0a2), (545,0x3e81f20f6079836c1aa0b2), (556,0x7c83c41d00e607203801b00d506803381980c005a02c014c09904b02380fa078030817808c04402080e0068030), (557,0xf907883a01c00d806b03541a00cc063830015009904302100c205902080e006a008), (572,0x7f83e41e20e806a82dc132078), (583,0xf506c035418a0b804c8258110018), (594,0xa682b00d804d01e00d405a029), (599,0x8003e41d00d806a831416e09904b02200f0018), (604,0xf907a03c41b80d806b03541920a8050027013208704201f00f005602400e006a0300148060028008), (626,0x1f20f407883701b00d606a83241800b0050026410e08403e01e00c205702401040700350148060028008), (635,0x8003fc1f20f707883a01cc0e406802c015a0a2), (636,0xfe07b82d80ee057), (639,0x2ec15809e04e021c058004), (644,0x4001f20f707a03c41b80d806b03541920c005b02d015c0ac04e024811008704202000f805702401040700350148080028008), (654,0xf907b83d01e20e607203701b00d606a834019c0cc064830016c0ae056028812408a044021c10807e03e015c0a004802201040700350148080028008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaed060081534247e0e9d029882b3422de04e505058095c07420386810ac4d4c183900ff857683a740a6a0531032082dac18020c5503aa806f4169a00ff04a4823fc183a094f0541848fc248e054f0a8f8153415ca0ae30a86816941226070b05ab813dc163a026f00d58067a037b04e70619403fe15da0e9d029a8190418aa0b4d03aa82dac26aa13ff0a8f80fc401fe090308fb825dc141600370508848141aba0195048b804ee055e02bf0660403fe0eaa0641057683a74169a0b6b09aa84ffc2a3e05a503858167c0c661265026f80fc418020ae502a68153c248e123f04f6803e40a6a0531062a803f401fe0a830096804dc027601ab00de80eb4042a0b5705a980f24231a133708eb848f42a1a0919043f82354123e091508f68363420b6010f00248288422ee0aad004a80b44054503c985ab828bc144e0a0b091e85434032a091f08f680abc057e01b3013ec0b541cf90215832082dac169a1265026f82bb41802054d02a78491c247e0e9d0298831540eaa136d058e813dc09f2019f04d382594136a145b098981a62033f0b6b07ed8045e055e156a807fc427c120e09010a8680cbc11f60b57027b8244428b215270089823f42a9a0494807cc2bb41d3a053503208315416d60909061f825f41506124709ff8547c12aa027d01f480fc40b3e05a50aaa812e200cb0aed0017800440c82001b05b58001400ca017300b7805ac02e20207010a82424187e097d0541829d4065a09cd03a581ab41b6a070b02738137c12aa096b00cf803fc135603c9021282b8c2786011705ab82d4c1246118b049e803e423bd03c9861f8242407d203f10abb854aa022f02070002827340e96064106da8139c12aa04df04be830fc1212017100b982bb416d60d9d01fc82b74163a0a17008b826e40792065d032d845ec124503c984b581d2c1212064105b585a3c0d3e0837033d8514c1279011785b582c74142e020704b5827340e96097d053a824241506017100b7805cc0c8213dd049e8045c07c603cd065f8273a022f0b6b058e8285c040e096b04e681d2c12fa0a75048482a0c112e0861061f8239c02e2016b00b981904228609230a858196c2a56168f034f85674006e0837016c8273c022e1448807fc2bb416d6052902fd81964189e0563039283d6407d20adf007f841840a19019f82738255409be06ad03a5825f414ea0895042f8225c10c20d51048482a0c187e08e705768190416d60b0f058b82d0c168e041d020d854ac006e0bd30627826ac268a000f069980f2413720c130b37832bc26660b9f07838597c033e03e307d240f261212097d05418255417a60a7503568313c13560a1106238069412d6098f04728239c0c820b6b09ee8287c127a0d37069d827841a160d0f08788344c1a2e03c90298815641e0e167700cf82e7c079a022d04e740f26135605a907e48323c24860d2a81dec17ec0b51032d84be829d412120a83061f82bb40c820b6b01ed80b7412aa03ef027381ae42d1a147906198107c0e0a03f9057082b7412d60741058b85bc4139e093d008980cb42a8a067f033d8402c04a609b8816ec25f4187e090902178450c2a56092305a380fa4047b150b0079c2b74084900658576800bc00220641000d82dac000a0c5506008019407de04e7035c85a3418660c09020f81c1415c60d9d03ac8368c14860b1705a1830fc18220be10610808ec2caa01f5054182a6c04f204c3011e80a04203204bc8032c2bb400220e9d029a8190418aa002f000d800140f8a006504818304423ee097d04bb82524141600370508807fc03ea00f304c281d2c0d5a0db503858137c12be02dd058b82d5c16a6151f048b824c407e2004906b183faa05bb097d026f8257c065e07c304a4838940f220985035681d2c0f960641057682dac18020c11057181dc415ca077902a781534247e0ff1074e8240c1e0e078f029a814c418aa079f03d681dcc045a026105db82ed40f9202dd0a8f8167c070d02dd83d382e14155207c103d48240c1116085303d78290c161e041d03b78510c0b5a0f75064780b7414fe0a79048b83dec126102dd852a825dc10a6097908b181e84130e07cf03e9850e420ce07b303ce81e94153611f705088240c006e0a0b0aa981e6c0f4607b703c981df40f321069016e80f240f7e0bd5034b84da40cba065b039081eec0d06103300ca81e14122e079505108069c010a0787023a81e040ed102dd854d82844006e0a0b0b01809e417a60071014280a1c1ac2141b055a80654001e0aab0922403ce15da0641062a825dc1536090308fb8282c12920c11074e814d4047600f3058b82d5c2a3e123b048b403ce15da0641062a825dc04760c11091f825e4153611f705088252412060037050582dac1802054f07f883a741e0e053500798547c07e20d5f06b083574032a02af015f81a5c0d3a0bd703ac8261c04f213690663403ce12ee023b04bc8240c14860b0f05a3803cc14fe0a85048b80b740d2e069907cf83e84050a03bd07d340b7614560979054d81d040eb20987013c80a14050e0f9f00d9803de26d2069c8079c25e412ee0a9b08fb8284412060a0b04a4803cc01ee03d701de81a64130e06770082c098c126100f7811d82a6c14220a0b0b01809e417a6028500ca80b742ad500f384bb808ec153611f7050882524120600370505821441112074b03ac8580c04f20bd3003880a141b060d61055a8545c032a0a1f000780af405ba02b9015f8245c05460cc3007b8365200cb0aed000883a740a6a0531032082dac18020c5500178006c000a00f300328255411fe0bc7060e807d41506123f0923815340a9e0ae505718547c24ca095102cf8169409be094700828256c0e96070b019780fcc070e041304ae40416129e0a9b053a80f6c08b2023b05ab85434122500658576803cc22de0065053a800441d3a053502988190416d60c01062a800bc00360005022d82b44159a123f0923815340a9e151f093285afc07d203f102cf8169409be0105012082a0c097204e505ab82d4c07ca070b028480f340a39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2410481847dc12ee097904af8261414160037050880cbc07e60d5901c38261c1c4213428120c190415da0e9d00de8547c0b4a070b05b58499409be059f01f880fa41802054d091f803e40a6a0531062a82b3422de02410541809bc16ae0b5308a58142403560a2f0505848f404ae03a100ca80fcc0cba03170374409be0c82070b05b58499409be) (ReplayFast.packedGroup 1 0x483024104ad8251c07e6032f0ab282d4c070d0241832082bb41d3a01bd0a8f816940e160b6b09328137c0b3e03f1060081534247e00f9029a814c418aa))))
def a12 : List (Nat × Nat) := [(50,0x7883801b00d506483001500990308164070018), (121,0x6c0280132094047822010e018), (123,0x7883b01d00d005801fc0e006f), (124,0x1f20f106c03581aa0c906002a014009904202000f005602400e0040018), (127,0x7c83c41c20d806b03541920c0054028813208404001f40f006102f01700a805002400e0040018), (130,0x2000ff07883a01a00ce06002c015c05e028013c08c0400180080018008), (139,0x8003c41d00d005801f40da04d), (157,0x8003c41d00d005681f40da04d), (207,0x5302000f107403601aa0cc06482c011a07d02e014009a048), (222,0x8003e41d00d506482d4132078), (266,0x3c41c20c906002d01500a204c824810c0840400140070020), (286,0x3c41b00d0056828013a09904a022010e018), (288,0x2000f907b83d01e20e807303901be0dc06c03581aa0ce064830016c0b40540288140099043821010007c03c01840bc05c02b81500a004802300e0040018), (318,0x8003c41d80e803801bc09e02f), (366,0x3c41b00d606a83401800a804c822010808003e81a00ac03801a8080030008), (406,0x1f20f106c03581aa0c906002a013208403e81e00d006102b00e0030008), (478,0x7e83d01b00d50668310128054)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9d057082b7412da0caf0294850f4021603bf01ec804a413aa0cbf049f80124012a0fd3033c84dfc1cfa0233009cc0afc0329010b84bf8242c150616bd05058519c07e20bc904b6803f418c6010b0a2f82752021b090b0505825fc085e03bf01ec82754197e093f0b78811e412d900f9857681d040eb209d5007c8290c146214550085c242c2d7a0a0b04bf82a0c28ce0bd3007e80fc4026e0bc90083c0d8418c500f983a0827540eb2090b0b5e8282c12fe0acf056682bb40c820b6b02178563c12ae092501f78139c0d72168d0a3c81c1415c60d9d01fc82b8415ba096d027c832bc278614530aa0824fc0ce6138c8007c011c1216002f0b5e8282c003609c904bf803a415da102300088190416d60005074e8315418020531029a826b415c60a110b468255c006e000f04e981d2c0d5a0db503858137c12da032f007c8290c2a3e03f102cf8358c070e105b099f403e62d7a090b05768190416d60c01057185a3412ae0037062a848fc2d7e09bb02a6826b41d3a053502988282c01f20107058b82d5c16a6151f0492824fc07e2135a8083c272412da032f03a5825fc1506064105b5808b404c209d505da8044c07961269009985a3c0272065d032d84b9201f30aed032082dac18020ae30b468255c18aa123f0b5f815340a9e0e9d029a814c4121616bd0505825fc150600f9058b82d5c16a6151f04928452c07e2118e807cc272412da032f03a5826ec12fe022d04ea809740315000f85768004401d2064105b58300415c6168d062a848fc2d7e004704dd82b941d3a053502988491c159a08630567822641aa21023001780014020e00f90007812bc12d9000f8023825fc12ae00fd001785af4135a0a1104858282c1506001b04e4800440c820b6b00028003c077e03d904ea8517c197e01330678824fa001f097f04ab803f42d7a090b001b826b414220a0b05418264411d20d1f0811804b4085e013700d580eb419de0d5700388545c143e01c9000782ad4224a0229008584aa4054e03030b5380c4c0e160d99015180cbc154e110d060c4041e2d7a090b05768190416d60c01057185a3412ae0037062a826b41422123f0b5f826ec1d3a0535050582b3410c60acf044c8354412fe099104748347c148612650a8f8137c07e2096d06ae8359c227a15e6807cc011c0022074104ea81d6412fe0aed00748190416d60c01057185a3412ae00fd001785af412160037062a826b41422123f0b5f826ec15ca0e9d029a8491c14160a8305668218c159e089906a88006c1392099104748347c13da10230002804b4085e1701009b806ac075a0cef06ab824fc00e21517050f8072407e2000f05a982ad4224a022902128108c2146010d011582d0c09be0e710ae783d2a01d30aed00238408c005e001103208001418220be1061c808640eaa0b4d08f0841ec037a116f06d183084183a10e708cb82d5c16a60c0f061e82854057a003108bd847bc02e200890a908416c00cb0bc905ee4011e005e001103208006c16d600050023822b410ee08b904218210410ea08af046282f7c238a0a75087a83544040e01f5091f8491c1a620e9d062a8300411821377076a814c40a6a0de502a682b941422006500748037401a208b5045b81ae41866169b060483d940e0a07590467823340d9e06e30997808ec21d208b3013c82d4c2e26066d0142822c4216a01948032c210c10820877043a835441a620ed5050884ddc118208af0505822e415060a750462822b40c820b6b0032822d40d7200f9046680f6c0476150d0083822c40eaa0f6505ab81c2c008a04d7027b80654116e08cf00d58309201f308c1045c822bc15060a7504568190416d60f47060481c2c09ae08b7007c808b4033a01b181e68233a01f308af050582a0c16ae0b530458822cc006600f880cec2314116e032f0460822e4115a022d04678062e022613310ae28402a020f08bb0455822b410860841043b821d41aa20d310880827941daa08b9053a80f6c0476150d013c822c4050203b301428360c16ae012d00ce80654144201b101bc80dcc03160e2f015c80afc11660bd70b898233c1a8e032701d34019610860841043b821d41aa20d31076a82844117208af0541829d400ca0081007e80f6c0476150d03aa804b4116201ab05ab80654008a02af077540196115e00370505822e415060a75046683d1c0d5a0701038581344116e04fb02588019416a608b3007cc3fd420b500658462822dc065e08cd07a3822e414ea08ad0130808b4176a08cf039480f340cba065b09144011e005e0011000d8001415da00650279803e4040e0e9d00238501c0b4a0f64807cc2424187e097d007c8034412aa147904b54011e00220065027982bb4005e0641000d82dac000a0e9d062a830040a620535002382f1c048201ff0083848fc248e126502a682b9415c616bf052185a340846094904a7825440b4a00cb0380830240e0a06cf0b4d81b8c0eb2095b0874825742aa2023b049683e9c2e2602850489809a6057a0da88083c2f1c15da04f309288190418220be1060e8525421ce00d101f781ae4165e0b2305ee830240e0a04c306d1812f409760107012bc111c0a150241861f8255415c6168c8023c2bb400220e9d029a814c40c820b6b06008315400ca04f300178006c000a00f900fa803fc247e124709328153c0a9a0ae505718290c2d1a042301f8816940e020c09038281d040eb2004704878037413090047807f82b440482090308fb825dc12f2098700238282c1422023b06b083e9a048316bf006e8032c23b6109f0483824440d9e06e30508808ec265e10e907d3823f4050a171305ff80af411f500ff880f8304201f30909006e825f200cb002f00088190400360005003281d5404e6027500de803e402e601710103820b4065a090904be82554139a114309678248a01f3002f00328409c04e60271013a82bb4169a116f0002800440c82075500de8085404da0269000d82dac1d3a0c010298803e403fe00ff091f8153c2a3e126502a68167c0b4a04df0319809040e15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ad0627826b4034a136103a58190416d61349036980b7c032a082902d4814c407e5010b84bf8242c1506012f00968450c0226010f09348275423da072f034f403e6121616bd0505825fc15060acd043182b3c11320d5104c8823a41a3e0aed032082dac01f201bd04ab85444026e01a500648026c021a0a430518828a428ce03f1021282f2415c6) (ReplayFast.packedGroup 1 0x86c19ec13aa09bb01e584c4a0217013704858282c13a6097f08f181d2c1506064105b58042c021a09d5009180f2c2136134b0b474043613a6))))
def a13 : List (Nat × Nat) := [(7,0x7883801b00d5064830015009902c8120070018), (35,0xf106c03541920c005401840b2018), (50,0xd80500264128088043021006c018), (116,0x3c41b00d506483001500990430164070018), (124,0x1f20f107003601aa0c906002a014409904382100fa07803401800ae0540280110070018), (127,0x1800a80430210072035), (131,0x2800e006002d810007f0300104078038), (133,0x12907c83dc1e20e006c03541920c0054028812808703e01a00c0054028012408803801b80d4040005), (134,0x5f81fc0f1077838015e071030015c082037), (156,0x14c07683300fa05c028013408800c), (216,0x1fc0980408184082018), (299,0x7e030017a0ba05a829413803c), (308,0xa603300fa05c028013408802d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71305cf814c42761016786d285942027b0b6b02d4816b40a620b7301308592c17320823034c403a60c8208b904578231c0eaa021305b5803a4119a05ef035681c2c09a204fb0259812c40b5a0727040682edc025b0b7b0b25403a6115e08b9054182f4c034a08c703aa801140c5a0a43058b803a4085e08b701df80f6409a208cf034c81c2c0253066f0334804360d46010b8359843a2008b08af0505817bc0bda05f3045f828440a6e019505ab8011200e30005000881904001e08b904578011c118e07550109800bc238a0a0b0811821dc108610f505ef82dac1eca0c33035681a8c116a08cd001b801c40bda05f302ce822fc1d3a05630508805bc02d6017102a68044408ee05368038c003c00e208b7000880014008e08c707b281ab4119a064103aa830cc116a06a30381822e4115e021300178471414160a830811821dc108610f505ef8006c16d6062d0521803a402e20c55091f802b42db208be8074c22bc141608b9021785bc4077e03d90068c22cc017312730467402b6118e075505b5818b416920b45058b82c2414860c9b0462822dc065e08770421843d40c820c550600848fc117e0de502a682b9411820a1103748097c0581007180178003c238a08af0002800440c820047046381d54186608b5001b822e41eca06ad0466803f40d7606b3035181c0c04260a0b05ef827b415061023043b8210c21ea0b6b066481b74119e10e901df803440c5a0a430217804b402e20137009e83a7418aa0c01091f801c4015a00a902d3822fc15ca08c1055a827bc04520a910b04808ac01720f4a8068c1ab4119a06bb03aa822bc0c820b6b02f6817cc0b3a01b7045f83a7405220a1100b7805ac0221000f8023800bc0022000505768003c09e60091061c8242c12fe00dd00688025612ae147904b64024616d6075507438501c0b460f648007c2bb4008e10230017800440c82001b05b58001401d20acd05678003c0eaa0b4d08f0841ec1d0e062f00de8179c0be2010b00b9805bc02ce016b00b88062c0122097104e68256c1a3a090f04d9821bc114a08f504cb82614209a0a8304f2844041a9e0d4d05088519c07e2166b07b182b8c07f20ae1056e832bc1666059d038580cbc28a6094505a984f8c240215b7033d8555c13b90091857682d340316064103aa806f402160b6b0743817c40be605e70317841ec23c20acf0566807fc021a0a310514828f414d20a6d004a80f64105601c90048830bc23ba094f04b28519c01fa0bd3001b80fc4026e16a10b3584074126e03f9057082b74022613e30adb826d2012303d9051e828c40be205f302f3818bc034a02f7003584ccc0122094f04a380abc1b4e1097049680b6416a60aff09f1812640d3e047f09dd40246147a01a5003584ccc05ee038d00d580f6401fa0bd3091c8331418c602af01bf8425c0736009100948471a039303d9056782b34108a087b04688241411fe090106a880abc01fa0d3305ff806ac071a01bf012083dc406fe09070aea806d2012b064103aa841ec169a0b6b0317806f41d0e05e702f98042c15da018b00ff817c4021a0a6d0534828f414520a3108f08025423b609090482823fc120201c905ff806ac034e01bf00fa82d5c0d32024104838097c2af5024185768150c26ea13f10488808ce077e101c80fac497c11f501c9815e80afc198208fa804ac19040eaa01bd02f3817cc15da0b4d00c5807fc16d6009504a78251c039201a500ca80af4057e0cc104894072600d60da70999824b416a60aff09f1849cc1f4a069709dd811fc12ba1557004dc2d0409350095832081d54037a05e702f982bb4169a018b00ff817c413da0acf056682dac01fa009b004a806540356038d00d2806fc17a6143b0034854ac007201c9044382584109e1457030a818640c3a09670806825cc20fe03bf07484072601fa0da707cc8072201370aed05a68062c0be205f302f381d54159e0acd032082dac13560857044782384131611dd06918259424720d510a33843cc07520d3301f8834442cd60f6304f182b8c07f20ae1056e832bc16660d3702ce829541a76070b04f080cbc1a161453094e83504039201f5012c82d4c1c7e03bf008983182012b02bd015f81a5c1cfa0b5705a9847b4122a11a3008780124026e009b080e80254077e0207833c824aa03ff0b6b0481847dc12ee094904af800dc1422011100ff80654057a02bf06608245a03ff090308fb800dc16d601a506ae82f4c1d1e03f10522824c42cd60699093983e9407f2155707d040446055e0cd106654043620f60b4d057682dac021a0955047f8253c128e0a830b78824b416a613e3050b807fc055e019500d58069419560f21003585aac0222095d099985a542ba101ff85a982dac24e6069904ae84da4077e15310099c0ca42891010d85a682dac0c5e107b056782b3401fa010d01df80f6402660a8300e485bc412ca09730994818641442145709f382f4a03930a8300fa8471c039209b480fac2a0c0c320cbf0a3f824dc03930bd30a9f82844034a019d809c81a5a02670b6b08ed8241412020911050884dd4197e0907047e829ec021e0f1900994043615da0b6b008680b72031704df06df4043601fa0b4d05b5818bc20f60acf056682bb4021a0a8302178450c025a114d009b806ac00d6133300c58515c122a0afd05ab82c74142e011700ca4062e229a0a83031785bc423da012908e380ca402260e1508058381426d20b1d0a928375a02530acf0566818641666147f0b8b84d1a021b0b6b08ed8241412020a110a86823ec16ae010d04888044c1c2a101d00d580eb417fe108d0091c4da42a49010d85ab82b3c159a1375030c8241c16661131047e82bfc0cee108e8085c2d3415da00f98a908547a001f00e905768011c2046002f00088190400360b6b00028242c12fe09c90b5e82a0c1416000f00b7805ac02e20201007c8274c0e9606ad09b0836d4037a070b026f8255c2a22096d08f18519c0752032f01f88042c1486042505718367427861453049f82d4c0a42168f034f844340219) (ReplayFast.packedGroup 3 0x167845f806ac075e01a5029b801a400d60f0f06d382d5c007a0033045982bfc026e062f0b7d8233c077e0113070a854ca026f0b0f05a28572a025f08b704578282c11720a830463818b419360a43058482d14169216f104598059c119e03bf0089838542b1e012f0805822c4026e13690b7484e3202e7054d05cf8596202cf08b304218210410ee087506a8834c4118e08af0455822e411760cbf033b81cd42de603d909cc8563c1161013d84628135c116e032f035c8231c0eaa0bdf0421821dc0c820b6b0466817bc182a1017080182c5c168a016700b9807fc027a04ad039381cc416ee15570467407fe176e0bb500e4c034c0e4d017382f7843d40a860e1b0b378158c1b66))
def a14 : List (Nat × Nat) := [(7,0xf106c03541920c005402640b2018), (34,0x29810007883a01c20dd06a834015009803e81a00a004402080e0030005), (56,0xf106c03541920c005c02a00b2018), (72,0x3e41e20e106c03541920b804c81e00c0018), (74,0x1c00d806a826411008703000d8068018), (77,0x6f82c015e0aa053027c11c02e), (86,0x7c83dc1e40f106e03601ac0d506482d814409804381800a00480180060010005), (92,0x7883a01c20af04c01f80e0018), (104,0x7883a01c209803f01c005c018), (116,0xf907883601ac0d506483001720a805102600f006803001500a004902200d4030005), (124,0xf907883841b00d506483001680a805002641100870300120070018), (133,0x3e41ea0f207503981aa0a2), (134,0x1f20f507503981aa0a2), (136,0xcc05401f40e205c028013409204401c00a404800c), (145,0x100078834016007f03e81bc0da04d), (148,0x3fc1f20f507883bc1aa0a2), (150,0xfb07903581a6052), (151,0x10007b83c41d00dc06c03541a00c005b02a014409804381f40ec06803000e0030005), (153,0x7f030010007f03701780ae04101c00dc060020), (155,0x70836816a0b005782b41480a104e024811402c), (158,0xf907b83c41b00d606a83241720b5051026010807c0300150092018), (179,0x2c995a029a10007883841b40d806a83401980c005a82a014409c04c024811408703e81d80d0060021010407003701800a40440180090028010005), (185,0x3dc1ce0c904b0238110087), (197,0x7c836016e0a004c822010e018), (206,0x29810007883a01a00cc05801f40e005c028013408800c), (228,0x8003f41f40f406e03601aa0d205c82d40f8054), (250,0x12c05602a00fa04d01a80c0050005), (255,0x8003f41ee0f407983701b00d505c82d40f8054), (259,0x1e20ef05601f80de02c), (281,0xa003000fe07d02080f806e035)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb048b828542d720195090583d5c206e09ed0872407ee12f20a9303318482c23ee12810716406fe1302062905b481a5c0ae2048502628067c12f20a930313825f41fe208530445843d40a6a062b099a82dbc037e01fb02ab824c4197e067f04c38188c201a0b1f059f82cf416820a1d058e840dc13d60c110b6584fac08fe05fd024d82b9408ae056304af8167c0652020f0b35822e2041f020f067a4067e16de06290313818ac12fa0b6907f88214c111610f502af8157402b6058105cd815ac171a09790872825dc266a0a91056282b7c15ca0485093682c740be205ef0b65811fc130a019f00df8155c12620f7307ff8126a0aaf0a2106544154e130e097d04c18154c0656070a82aac30441172127109c8825220aa7098302a6c1c040e1604d1037441516259e09808242c09140be6097a811ac121418fe0e5c80ccc05340a7211f680c4c0624046a019882a0c22e4260e0c11093682b8c0a77059f0b35414d602b613148294c25e4147e0a2904458214c1fe2100d00d9825d402b6051f887a8157a0a3b0981015f80af417ae050d85ab8245a0a17085104458214c11120d51067f823741fe20a67069f8340c1a120a6b068d834641a2a16b506878342c13c20d3b06f383dbc149e13948284c18640817040b09f24141e2d6206430a008240c14f20fde80adc056c0a8a0978810ec0c3c043a0ec28021c010c205d04fb84458214c1fe202a1014e80a5412ea0981087a8418a053f029f0b5b413961fe208530445843ac20ca09748270c39dc052a04668121c198c0cb60195012182612099310f502b1413160d3209808261c196c0cc60985011dc08ec19d9006f854280a6400dd00d9806c8138412bd04c1854283fda097f06cd07bc412f6046e023904bb812ee0cb20984825cc17240bb610e2825bc1a8c0d960f848259c2a7c000a0f4481c1c005c140a09ed050d83bb2014f0b65033d83ac2014b0299054282814041e0157020d4000e00060c6700528029c23860382824cc17540b9e04988258c2a1413da029900ab852a2044302390656840f200330221000c8093c095f0029013d8401a095b05e502ee812661e6e0028824ac222c10a60ff104ba843d41f65049385ab8198c0d35047588fc825fa08d309ed0aed4116e1b36064100268116c14560a2d07f94116e009a09ed06bd8538c14820176822cc27b400ea0d6d0515801aa088f04c90219c2eec0b890181800c8060208530a0304ff8109e1dae017680c0c083c00520181074d41076130a021b82f783d62039b021b00e68009a083709ed0729852a208270069003585b0c13fe0f310006c00341b9903f182b9815e40b620ba701f4c164421d103e582b38194c0aed03e3803a8311c07b709fd001540f660e52098481e6c03b42a1208b881e4c0ee4217210bd01dfc3d2424ad03b38279810a4083e03ff006ac035412bd03ad8667825fa06eb02bd053f8434c00d2034b00d2836a406ea037781bb80cf2075304e7035780e6e274203878b32812da06ff1241048140526028a014908ee40de606f2037f087382c842901037f81bc8465410f20fee81bcc465414a60b29087383fe41aa9029b814980a6c0e05037384c6834941a2a10f3056482244158a0ac7042c8352c1a9e08e305658508423950225873680fc40006041e80d7c57f4044a08b680cdc06bc02ca019a8197c257c125e0aff0196c1254064f1201018bc5aac183d031383ae83ec206070c0102ab85d24219610e6817fc43ac0a9a0ba10873810cc08cd02dd83888455205b30b7705ba8398a05ab0ba9073a40b4e092616ab065240b46150a03dd014a80ba205830a09015cc29cc1b0902a788b6822fc1cde08cc8151c2b5427990281827582d2c07d604330213811a4098a130a813cc2b1416020b1d02c5815942d950275854380f2c193a0f208139c187c04e306d502e1409be15fe136e8136c1d5416da0fb4812fc2d1415fa0f94812cc41dc004d0241817f80be4146a0a2501638094c047f0bd107d3408ae14660a3101e68309204530b4f06484084e19160ed280e2c2e842cb901ab850a82a74188d016f83a884eba02d704bf0260839a202cf03d906514044e000e020500134043e135a019500a58050c219a09c28074c3a041d6900dd80dd807f2015b023f0380401c62222051e8022c1c3c1b65002f806e845ea003714450a218051415b210e08008c3d641816072a8007c001416d6001b000881904005e004708118003c10ee08b90421822bc118e08c505ef8471421ea0a8303aa8282c04260071002283a7418aa0c01091f8491c0a620535045f837940a9a0ae5046082844152200e9052182c5c168a0b490087823340bde06ad080b81c2c04be04d101168188c09f600ad063782ddc03fe065d032d81c9c038a08b10283806540066107c8087c2304118e0755045c8043c1166012f087481a8c0e1604d1088681b44116e08cf0aa280efc0226025d009ec19fc2015012f833681484022b0ba9024c4043e118208430420821dc10ea0d5106988231c0eaa08ab045c822ec14420cef065585aac021e0115045b8233c09a216f30a4f847c404c500e9843b8210c21ea0641062a822fc247e08c105488284416d60c0102a6837941d3a053502988231c0eaa08b905418231418620c150317818b4266a08cd02ce81c2c09a208b700748043c0092012f079480b4c059602d50467839f40d961123015f822c4032a010100198069c19b1012f843b8210c21ea0641062a822fc247e08c1054882dac1802054d074e814c416a613e300cf84eec037e04f7070f8233a01d308b7043b8210c21ea0641062a822fc247e08c1054882dac18020ae502a683a740a6212470462822e411660b5309f18067c277603af027b8233c28b203bf0989846b2008b00710002800440c82000f045c822bc008e08c703aa8084c10860841043b821d41aa20d310811822ec115610ff06a9800bc238a0a0b054182f7c003608c505b5805bc02d601710100803a4116a06b9026b81c2c116e032f009e804bc0bda05e702f88059c0089) (ReplayFast.packedGroup 4 0xae302a482b7c0c9206c90362825e412fa045f024f82ec4152e04cd03fb80c8c01ae10f908fd83af208ff097b08fb8486c12ee0981014a82a14141601cf09bc841c403ae01d9017d80b9414620a0f048b811fc169a08b900768009a08ff02950542847dc14160c1101e6809bc00d209310ae082ff208af0981014a8051c029e097502ae81584172a045d05c481bdc0c91001384c280c2c12ea000508fb8304412f6001300e780744029e055d02b083a7417120ae5057181b24068206c5024f80c8c03d20be3026a80ebe1b9a08b88009c001c00260bc9045c40e9e130603658380806fe09a2070a80cfc2dbc0c52062703158260412fa0b6907f88214c111610f5034b813141746019f00df819d40c2a0581030b819c41f4a067d02c38261c0ac60931058e84bf40ad60b8d015181674166e11f70b65825dc21d205ef02f98386c0cc6047f024182a64130a120b01d780cac1cd6011d00908257c094e0bd905da80d94074e03b9022b40cae063a032b022bc1c2c130501bf85b4818a4098a0981034b8189c0c56097d07f88214c111610f504bc814d4037e097702b5815bc09920b1d05cd807ee15be10e480dfc26040c520b69034b81314033e097905498189c12fa0ff104298222c21ea0535031584cd416de048502b8806fc03f60b1f059f82c7408ae066307168482c23ed0457850b84eec2d960ad5026480ca6173610e480fdc25e41526097d07f88214c111610f5029a81314130206970311832fc0cde))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x57304be82e240dee045f057182e9c1bf60341087484e24064604cd85d982f8a09070981014a825ec062211f705058486c12ee05f504c280f3c094e047f00a78120a094f097b04ba8051c153e049f80e78126e03b601748241c2604130a03cf04bd80c4423ee121b04bb82d9c052a0a850608811fc028e045702ae81584172a0b89037b8150c15ca) (ReplayFast.packedGroup 0 0x8ab045500a38053c1ba2055d02b08498c0af2))))
def a15 : List (Nat × Nat) := [(1,0x2f80fc06202000fe07d03301900a804502100d405802501100780320150090034014004), (6,0x8c026012a05801c00d4032016), (7,0x7883601aa0c906002a00b2018), (8,0x4001fa0f4076037c1b809e04e024811407c), (9,0x2f015408c03fc1f80f507883601a80d006002dc14008804201e40d005c02b8120080038), (12,0x70026010007f030815c0920380100064010007), (13,0x3f41e60e406d83601aa0cc064015009a049), (23,0x1580a803601a008203501680a4018008), (33,0x1800a9052810004a005), (34,0x8003f41f20f306e02ec16a07c), (55,0x9402a00e20490148098048008), (56,0x4001f20f407903c41d40e406c035c144078), (82,0x8c02a013007102b8124070029013006402c007), (83,0x3c41c20d7067831815e04e), (86,0x4001f20f407403601800b405402600f0038), (106,0x1800b602000e4052019), (108,0x1f20c005c8100072029), (110,0x1e20e406482b01520a604380b4050005), (116,0x15a02500a804501a007003001780b405200a), (135,0x2980e8070034019e0cc051021c0d806002e0140018005), (137,0x11804c015c0aa0380100064010005), (138,0x7703b41d60b0057829811c02e), (151,0x2000f107583a01a00b0057829811c02e), (158,0x1fc0f1077830015e08003f81d80bc04101f00e0060020), (164,0xcc0628210092045), (173,0x1920c7060015c08e040), (179,0xa003000fa07102080e005a020), (181,0x7b83d01780b705a829c10a034), (183,0x3f41e80f1070833417807c), (192,0x32013006802b81400920380100064010007), (196,0x14c06e83300d805b028013c09a00c), (204,0x1920c5060013408a040), (205,0x5301980c9036014009e04d024811c01e00c), (207,0x1d00e106f83741ac0c906002c00e0040), (213,0x9481c409a030016808001c008), (215,0xb603c8164092036), (223,0x8003e41e80e806c02e416e078), (226,0x18e0b6054029c10c026), (230,0x2300d504c015409204501c0080032008), (253,0x1cc0d6067031c11e046), (263,0x15606b01d80bc057024811806e019), (265,0xf005b82bc14e08003881b00d005001c00c0052008), (269,0x8003f41e80ec070835417607c), (270,0x17807c01e40ec07102a80e006a019), (272,0xe004c02000fa06102c01540a00350148080032008), (274,0x2e20d806a82e014009c04c82200fa04d01e00d404001d), (276,0x3fc1c20c105f02e0160040), (277,0xa003000fe06102080e006e00d), (282,0x3b01ba0da05802b414809e049023011402c), (285,0x5301e20ed05681f40d8061028013408800c), (287,0x58029c0e006702000fe06e03081780a004f026808001c00d), (288,0x5c41c00ce04001fc0e2061027813404000d), (289,0xa603c41da0cc06002b40aa050026811008000c), (300,0x6402600b005002481180880380100064028008), (303,0x38419a0b0056827c110087), (310,0x3e41e20e106f035c132060), (311,0x3341920af0568280110087), (312,0x7f83e41bc0d806b831812c056), (313,0x7f83e41b00d7067831812c056), (314,0x1e00c003f81c40d004f02080e006e020), (316,0x7703781b60d006782c01580a004e022010e04e), (320,0x6b030417e0b505802a4132088042815c050018), (333,0x8003e41ec0d805c01c40d2049), (335,0x7482a40f2069), (337,0xed06a033018a08d), (339,0x2980fc066026010e06c02a814003000c), (348,0x9781840a003000c8038018008), (352,0x9781840a003000c8038018005), (360,0xb801e40e206e03601840a0029), (361,0x9702fc14e071027810405e026), (362,0x7682e815e0ac055828811402f), (364,0x1dc0ec075837c1b60aa), (366,0x1fa0fb07303901b60a2), (383,0x3a01ce0c906382d41600a90510248114028), (385,0x1d00d706a83401920a20490228110048), (393,0x3c41c20dc06c0340182060), (395,0x3f81be0c005f82e816c041), (403,0x7f03b81be0c005f82d81600af053023808202e), (404,0x1de0d6067031c10c046), (405,0x10007a03a01b00c003f81dc0ae040), (406,0x3f81dc0df06002d81600af053023808202e), (407,0x1fc0ee06f830016c0b0053021c06c02e), (434,0x4001f20f4074036016e078), (441,0x36819c09e04e021409c006), (442,0xf806602b015007d03c81a00b0050026811007002d0148090018008), (443,0x2f00f804001f40f206802e816007a038), (444,0x114086042002800c004), (447,0xe806002c0132088042010006c028), (449,0x23204601b80bc032007), (451,0x3d01c80bc05c02d41580a804a0210068024), (461,0x7e83d018a0bc05c02d41580a804a0210068024), (467,0x8003d01d00d806002dc0f0040), (468,0x7e83e418a0bc05a82b015009904a0210068024), (470,0xf907883701b00d006002800c0040), (471,0x8c030013005802000e002c014), (473,0x3e41b00c005002641280880438100072029), (479,0x38185e01f008003f81e40e406a0320160070029), (484,0xe0617807c01fc0fa0790350160070029), (486,0xd8060028011008403c8100072029), (492,0x8003e81e80ec06002f00f8040), (493,0x11804c00e004001900a003c010007), (497,0x4a413005001c00c004001900a0030010007), (498,0x75834019e0cd06202300da04c), (500,0x3a81cc0e406b83541a60a2), (504,0x1e80e607203701b00d706a834019a0c405102300a804c), (517,0x3fc1bc0b7050027c11c087), (521,0x12808c0310150098046022010a06802c00e006a0300148064010007), (525,0x2300a804c01a00b004601c00c005202600c8058010007), (526,0x10007a03b01c20d506002ec0f8040), (531,0x6402600d0058028012408c038010006402c008), (532,0x6402600d005802801240700270100064010007), (537,0x7b03cc1bc0d806b82cc12c056), (547,0x3d81e60de06c035c17c0b705302580ac036), (554,0xbc03d41b80d806803341920c005b82a414408e046022010e07903a01c40d005802a813008a04001c00a404e005), (555,0xf507803601a00c005882200f20550228100052005), (556,0x2320a803401180700290130058010007), (557,0xf907883a415005802481180700370148058010007), (564,0x150068027812407003701800a402c007), (570,0x800300132060024811c080007), (575,0x1e00e106c03501920c0044021010007903a01700b004402000a4048014), (577,0xf507803841ba0d806a030016e08804201e40b805802000a4048014), (578,0x1c20dd060017409a040), (585,0x4001e20ee06802b40e006d), (586,0x3e41d00d70678300090040), (588,0x2300f906c835c18009801c006402c008), (589,0xaa83200d00580280124088008), (591,0x6a03200e806802e01600aa0500248110028008), (595,0x6a032018007403881a00b80580200050010005), (598,0x2300f906c832418009801c006402c008), (599,0x70026010006102f0160092038010006402c008), (600,0x15007102b8124070029013005801c007), (601,0x1480788320180079038812408c008), (603,0x8003fc1f20f306c0354152078), (604,0x3e41cc0d906a831c10c046), (605,0x1e20ed06683000f8040), (606,0x3c41da0c003081740aa040), (607,0x7c83cc1bc0d806b835418c056), (608,0xb803c01000710370140092029), (609,0x5301e20ed06002b40c2050026811008000c), (610,0x8003b81d00d006002c00e0040), (612,0xe806c03401920c6062028812408a), (614,0x7f83d41e60b805b829812c036), (624,0x5802a414c0a404401e40e2069), (626,0x3c41b00c606002a4090040), (637,0x36018c0c003c81a4080029), (643,0x12807f83c41d20c906002dc10e0790200090032008), (644,0x3fc1c20b7050027c11c087), (645,0xddc0c004f0100042019), (646,0xf106002c408002c), (654,0xff074034018007d03801b409a040), (655,0xe806c03401920c60510248114048), (660,0x5381d00d8068033818006e02f015c080021), (666,0x1d00d8068032418008802b813c08e040), (669,0x7083741aa0c9062826412c018), (672,0xe4070837c1ba0d6066032418e0c5060015c080018), (674,0x3f41d00e106002b40e0040), (678,0x4001fc0f907a03c81d00e606c03580f0076), (681,0x4001fc0f407903a01cc0d806b03000f0040), (682,0x8003f41c20d4064830012c0840300120080018), (683,0xa703bc19c05e028013c08c02f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97b02a58240c01da09ed081b8052c147a0a3705188290c053a083d0a338509409960949048b800fc2722050501fc82b8c276a13f305af812840e5206510332843a42232063902b14152e158a05df05b48191409de1083057182b840abe080109be4141e16aa091705ad82604206e09eb0608829bc12fe0a6b045c8177c2bfa0a59052d82974148a0b15058d84cec0a96094909c88421409c60d9d0571825ec0a0e0ae102ad815942806054f040084df412ed056584bd82614060e02b101e783e420a9f15fd0a0181d3426f5054b848b827ac14d608b90afe8296414b60a5d051b828c400820d5b06b2839842ae60c1a8283c25d414de097f0535822e40bbe0b15058d8157c2d6209eb0608857f414b20a5d051b82c5c272213fd01ff825f412be032302548501c07de097b09378134416b6100104c08500c130a030701e7830b209a3097b04af827ac14de097f0535822e40bbe15fd052c82974146e0a45058a82c6c120600ed0265800cc122e0b51049883284203601d904c38073c060e0985039f84dea099709eb051b828c41da104a984f5830442bfa04e30273813a41206140304c28329c1faa02db0253c4fe41261015b80ad8152c12f9048384818252401c2045d81878310208af0a6b045c857f414de097f051f828dc13d6014700768177c02e9045584818252401c20031062080c24061e12d504c240ab6165a0b1f04288222c10a6088906a8823741fe202ad05248291c1a520163018cc345c1a2616b28156c346c1a320d150b5a823741fe20b2b059683dac1a1609e1069d8294c163e085104458214c11120d510699841b41a720a4f068184e4c1a110251858582c5c049e025109e08261a051b028d00f8c0ab405c501c180e080c6403e1041185ad8190c0e7a114081b4c1bb40dde055e8084c04241bdd036781b481c5c06ce071901fdc320c07bb0d2701e8c39642d6903af858180fec2ae10331863682602064b08b904bf83cdc0417020b001440c4612be04cb0254831e2048b05f70122825da05c309810542809bc126202df04bc8150c160212170035832842666095f0b2c8104407fe03ae816fc2a5c230d02db85058383a0027097b0188847dc14160c11022b8004c12ea029d00a38129c039e003d04c08076c122e0175064482a4c12ee097900dac2c042b490013822b825ec06220c1104f6847dc16d20013014a80a7409f602a104c08157415be0b91099d849b4007a00698ad28245a00270b69022b825ec062200ed08fb830440026045500e78075c03b601dd00ef80bec06ae003d048b801a4036a06f3037b80b6c12ee026f049880b7c130a03cf0170818bc06420a9f054b848cc0abd032188c38373c05cb097903098261a05c30b69041882a840abe1187091940b7e08ae11f702fa81abc05ca003704a440b6e150a097b0188847dc243615f5001b826140d5e094880dac2da412f600ed08fb8282c1822033d01f084e2407ba03cf05f5818bc0c1a0613030d8261412fa097902fa8500c152e10d704bb849bc117200270508836c40a9e0a29016d806ca00d311f704bd80c4401da0013022a800f4122e01cf01ab8077416d204570608801a413e2003704a4806d4067a02e101e782fac05be098502fa836c412ed01b5837b820e40d6a055f02ae82b7c20c2126c8034c47dc12f6003d048b8073c03b20a850505806d400d207dd0b4f400f6141601ea8009c2da408ae097b0188803b423ee0a0b04c08004c007a091700f5c283c00661070801ec00f41172097b0188803b408ae0b6904c08004c039e035700ee847dc18220b5700da827c4006e094909c884ff415c60add01ff825f420c2095f04bb849bc06460a99012180d1c0682075b037b81a5a036b08b904bd8073c03b211f70505830442436107104bb828cc04de00690929824c41c8e004904af400f612f6031100768115c16d2098100098073c06ae01d908fb8282c1822003d00da8486c20e2097705198283c00d20917032181f6c17f60c1680dac260416d200ed08fb83044111608530019800dc122e094905ab806d4067a03410a0181d7c0662098504c380f4429d2062d0317825f416de0619019180c9412be03ff026a84f5c2a8d01b584c082da41fe20755037b81f840fc6062d031785d24033d003d81ab8077c03ba01d704c080c4423ee0a0b06e685a7c004e09f1001e800cc147e091705ab806d40eaa06f707cd81a5c03d3024304bb406d614e60a3f051480cf40682075f0198818bc130e061b030c818340c26050b04be825e413ca01eb019080c64190e01b5003ac2aec24ad001384bd80c4423ee0a0b06088052c028e014f04fb825dc0ac20e9d079a8152415be097d08308245c14fe0069003a80764069601d1019e80d040662032300f48261c12be00130a0180eba08af097b0188803b423ee0a0b060882c64169a045f045c801d403ae034900e78051c029e09f704ba81574054206f7022a8115c067a034104c08257c0662050704c3403b6079a00ed05a6822e208ab0c1105b4825ec23ee014f00a3815840a860979054b8152412fa0adf02ae81bdc0296097704fb82a141416045501a480d2c06b60069079a8117408be02e507ca817d4122e0985023fc0f3c1c0d045f85a68324c1171045584bd80c44067a034101e780c8c130a095f02fa8115417d5045784bd80c4423ee0c1100eb80d24039e014700a7815740ac206f702a480d040646097c8172c0b9412be00d708fb8282c12f6031104c080a54094e0b69090d825dc150a0c1105f5811fc028e014f022b815740ac206f702a18152415be033d04bc825f41f2a034901ad82a5c283e091707038261c130a073f0a01818b418ee08b88172c47dc1416097b018882604052a04a705b482a1418220483022a80f3417d6047f00a38053c08ae055d02b082e54171206f702a18152415be0649019e825e412fa035b054b8507c05ca11fb04c34115623ee0a0b04bd80c44052a04a705b48486c12ee0a85060883fc416120b0f05a6822e401da0c93003a8075c06921253003481154039d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa3f00098261409420ff104298222c21ea0ac50076827b4206e09770afe82da4147a0a290a338132c1292003301f78245c280e04e7025483f54194e0b1d049880d4c06aa0c2f04c08556c130e03b9071f8557c0acf067f033d81556204209788250c3fc410a6088b087a822e40bbe0ac50481803b413da103704bb857f412f6014b01838073c007a107100ec8077406ae0917001b830bc032a094904c08198c272213fd05ab80ffc15c6097d04af813ec06460fcb01a080d1c1262064108154004e158a0977045c857f412fe05df05b483fc410a6088b087a8500c0e9a11e504bd8152c120600130250849bc15c605548250c25fc1fe208530445843d4117205df0562825dc2bfa140305b481d3423ca) (ReplayFast.packedGroup 1 0x6a7040104be80ffc12be032304bf8177c12060ae3027d82b8407f20add0521828c4146e))))
def a16 : List (Nat × Nat) := [(9,0x7e83301920c004381e40c005c0200084030014), (30,0x35010807402e01600aa04401680a4028005), (52,0x7883341800a0047022008002c), (58,0xe0607203781980c804b), (118,0xe106c030011008403c8100072029), (132,0x9a02d00fa07901a80b4052014), (173,0xc9063830008e040), (218,0x3c419e0cd0568280110087), (224,0x15606b01e40e605802b815408c016), (244,0x5301e20ed066030015a055028011008000c), (245,0x6a02100e805c02c015408802d0148050010005), (248,0x17007802000e2068032814006002d), (261,0x11804c01840ae038010006402c008), (290,0x1c20dd06001740aa040), (296,0xc005b82c413e099030817c0ae040), (326,0x17007802000f2071032814006002d), (342,0x377030013e040), (365,0x5e410804401680a4028005), (367,0x5c01e008003881a009e02f), (368,0x5c025011807803341920c0056828011008704001a00b004001c00a4028008), (370,0x1c20df06001f809c040), (392,0x7b030017c0b50530258080036), (396,0x3621924180040), (400,0x5c01e00e106f8300100071034014008002f), (402,0x118070030013005702000e002c008), (408,0x17007803000fe06c0340140080030), (425,0x3301920c0054026412e08703c81800b80440200084030014), (435,0x18841fe0fb06001f40f6040), (436,0x7c83dc1a00c906302200f2048), (471,0x3fc1c20b7057828013e099), (488,0x363192c180040), (494,0x64b06d03000b4040), (509,0x18841b40c005d016808003a), (520,0x3fc1fa0f106783341920a9), (554,0x1e20c005a02a0132079034018008003c01800b4028008), (555,0x14806002200f206802a8124080039014808403a005), (558,0xb405401e40d005501e00e006a0300148090028008), (559,0x118070830014205802000e0028008), (575,0xb803c00fa07903881a00a002d), (577,0x6002d0150079034015408003c0180090028008), (595,0xc0058810005c02c), (613,0x15006802200e00600290120084028005), (616,0x35019a0c906002d81620a803c81a0088040010807402c005), (643,0x1920c506002c4152079020008403a006), (677,0xf907083501980c9054826411008703c815409a018), (679,0xfd070834019a0c904c821c0f2060), (682,0x14e06703000fe06e02b812408000e), (690,0x7e035018007903881700b004402000f005a014), (691,0x29c0f1077830015e07f02b812408000e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x585024484da40922016585d581a0a010700b1048183fc410a6088b0528829bc14d60a5d052d82964002610e704bb825fc117205df05b4828fc147a0a310521843d40106019501c680774034a016504bd80a5c0a660295097f8260202cb0985045c857f412fe05df05b480c1c06f601cf01ea853a42bc203ed0a6c4020e0162090307f88214c11160a510537829ac14ba0a5b052c8004c21ce09eb081b825dc12fe08b902ef82da4147a0a29051b8290c21ea019900418260425fe030b04bd80a5c234e03ed04af859ac009a002106bc8059402b605608185c29bc12fe0b6907f88214c111610f504bb80664016209030535822e40bbe008304c084bfc130a0a51052e8296c14b20013087380504060e0e9d02ae81584172a030b01bd80e540601030b8537825fc16d20a6b045c8290c11ba075f01dc80d4c18a50301845c857f40601008384bb80664130a00b1048183fc410a6088b0528829bc14d60a5d052d82964002610e7045c857f412fe05df051f828f4148610f501e780a540b1602e3084b8020c06f6038901ca80a5c02820e9d0180c0cf418e200ef80778252407d61406814bc0a5c1171008380588240c1fe2085304458294414de0a6b052e8296c14b200130873827ac206e08b90afe825fc0bbe0a3d0514828c4148608dd0428822241aa20a4700b185acc1a260d170524843d415620309018380c040616094904bd8578c237614d708d384b8c1c1205e701a58022412be04e7048b8020c1a5214350a718329c157a09e502c6c2adc24ad058b848180a54130a03cf045c80e4c05d6037b018380a5e29ae097a8058c3fc410a6088b0528829bc14d60a5d052d82964002610e704bb822e42bfa097f02ef82da4147e0a3d051b828c4148610f50a64825240162029704c280c240b16058d01e783e2c06f6019901c980e540b2212e70afa416461e6a016d041c80cf20b1b0ff104298222c21ea08b904bf8177c2992094904c280c2412ee15fd04c082d6c0c86058d07c580dec256a019901ca825ec1e6a12e300b6813bc0679058d84c0825fc0bbe0b6903af853a418a6019f03164162e130a0949015e80afc0aef091701f0c2bcc2b19029787f88214c111610f5045c825fc0bbe10e70a648252412ee15fd014b8260416b6064308f084b541dd6102d018784ad4122e065d00e780a9603ba0da8814bc3fc410a6088b087a822e412fe05df087385324129209770afe82da4052e03e105ad8478425aa0751018784ad418a6062d00e7817ac03ba12fb097980652052f097f045c8177c16d20ff104298222c21ea0293014b80a9428ca055d0978815a6254a130704be40f861fe208530445843d41172097f02ef8439c2992094904bb857f416d20569026d813bc12be057709c480f8425ea129f0629825ec12fa13070187812820aef15fd04bf8177c16d212f102bb8261c25ea129f067b8186412f6097d09798161e061e0e4e82bbc0c7c278a033f04bc80d6c0c2a0605097980b8a0ad30ff104298222c21ea08b904bf8177c21ce14c904a4827ac206e09770afe82da423fa140704bd82b4c15ae0ad90187812842712056900a0815c42612097d048b82d542b55056989c4822e42bfa097f02ef82da428ca10f9097880cf417da035b01904128612f60ff104298222c21ce09eb081b825fc0bbe0b69087a84a7c2716097d04bc815c4251100b1853583fc410a6088b087a822e414de097f02ef8294414ba0a5b052c8004c21ce0a430a648252413d6103704bb857f416d20a3f051b80384019e04f100588257c23fa1407084181014080e097b056b82b6412fa0f670a0b824c4130202f10250826140ae2056102b48056c2712138b0943415c60282015702b7c4c9c039d05698535829bc12fe08b907f88214c111610e704c080bc412fa1407056c857f40bbe0b69051f8290c21ea08dd02b0851942812015b097882e54250e0ea501908185c130e054b817e812a6063a01ee8250c29ac14de097f045c83fc410a6088b05288297414b60a5900098439c09e210f502ef8290c2992094900708033c12be1407056b8505c130202f108418101412fa0ad908fe825ec016209770afe82da4147a08dd01e7857d4298a02fb01ad8306c028205610a328502425e20df305ca80d4e1d4a09868178c2da4052602970a044004e12ee097f045c8177c147e0a3d0514828dc14620a4300098261406a60e4704af8128408020ae30570825f4064602f1006b8033c09e20cdf04a482604210a13f701e7825ec08cf03070a6240bc613da10370562825dc117215fd02ef82da41fe208530445843d405e210850271825ec24de014b02a580c1c20e201cf00218077406ae0c2f01a08260416b60f1c8178c40dc12ee0ff104298222c21ea0949017880c24240a0edb048b800dc00860b550b368119c1efe09810b5880fe20943097f045c8177c1c8e095f04c2827b4206e0ac504bb857f416d213910841859ac129204f10277830ac061202f109028245c09420edb001b8010c095203cf02acc0abc1f1504a984bf82da41116085307f8826040c86166d0572813240b3e04a90318818b4063e062504c3412a61302064305aa8261412ee097f05b4815640b3e0dbd0318818b4126203d5031283e2c06860987033180edc1c2a0e13034e4128616aa098504bf822e42722094901848420c09de04f10b358177c1c8e095f04bb857f416d20ff104298222c21ea148704bc812840b3e0631031680f540c4a15dd07c58261c00c20643033180abc063e0eb3070a825f40a6a069d01a183c24126104a1845c83fc410a6088b087a81574290a0f350b58825f4130203f981e7856b205e309490184840dc1fe208530445843d4267609f700a18157401520f350b5880bc42bea098081a9c004c130a09ed081b82b1412fe08b902ef82da4147a0a37051883fc410a6088b087a8240c01da035309c882524006e03090a97831cc0542029d06b384cec0ab9035384f6840dc12ee097f045c8177c16d20ff104298222c21ea0ae301a984cec0286056081a9c0d4c1171) (ReplayFast.packedGroup 3 0x77605d602fd018e80974260100ef845c8038401dd01d985ab82bcc111608530a0e808d4087a04828041c02c412060ff104298222c14a20a6f05358297414b60a5900098439c12ee097f045c8177c16d20a3d051b8290c21ea0985004180af4055e02bf048b8260415e60b57058e8077403b20297056b810e4087a140704a48038c06170309062040a5e15e60f3101f58330a03b30917057982614120609eb081b822e42bfa05df07f88214c111610f5029c82b6c0a660ad90661825ec280e0bc90183813a412be01cf00ec8378a03bb0981048b82d5c15e60ff104298222c21ea16b1027d84bfc1fba069d056d8261c1736))
def a17 : List (Nat × Nat) := [(9,0xcc064830013808703c81800b804001e0084030014), (65,0x7e03301920c003c810004201d), (88,0x6603241800a903c810004201d), (119,0xe1064830010a07902000e4052018), (178,0x3f81de0e606702b815606e), (236,0x3f41e20ec06e83681800ad054027810a079034015408003c01800b0028008), (238,0x17106b02a00fe07903401600ae04f01a80c0052007), (331,0xfc07603101800b00568290138099044021407802c), (338,0xaa83300d805c028013408802d), (376,0xe106482e013208503c81c40d2018), (384,0x2f00f8070832418008504001e40e806802a8100052018), (389,0xb405401f40f206801e00e006a0300148090028008), (496,0x3f01d80c005a02b415209c04281f406a02c), (508,0x3e01e007d03c81c40d005702680e006a030), (563,0x3f01e008003e81e40e206802a8134078030), (592,0x1fe0fd06a03241880c004c82180e806803001700b00500268100028008), (596,0x15606b01fc0f205e02c015c08c016), (677,0x17106b01fc0f205e02c015c08c016), (684,0x7e033010007d03a01c40b8050026811007800c), (692,0x3a01c20df06483141800990428120080018), (695,0x6a01d00d005c02c01540a00490230110028008), (696,0xd403a01a00b805802b81540a004d0248050010007), (699,0x3f01d80c005a02a413808503e810006a02c), (707,0xf807802000f207103601a00ae05502800e006a030), (710,0xe0607703901a80c8047)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9eb081b814b415ea08b902ef818b40c4a098701e3838542bfa0ff104298222c21ea0e7300ab825f4285e1557018e8252416ea11b302bc8207c25dd015784f5840dc15ea0ff104298222c21ea0e7304bc8055412fe0b69070c82cfc120600ef0296822e40bbe062d03128261c078e06030a72825ec02a2094908d98032202a309eb081b822e427221489020480c3412bd00c984298222c16660903057a825fc117205df05b483fc421ea14cb0241800ec006209170ad5831fc0cbe14be804fc290c14de0a6b052e8296400260083005883fc410a6088b0873827ac206e052d057a825fc117205df05b4818b40c4a098701e3838542bfa0a5b051f828f414520a37046e8214411120d5105288291c02c616b306898345c149210f50a6482524236600c903058180c178a097906948257c13ca031f006780d1c076e035701a680d4406aa0e110054802ac17da0437004f8390412f601cf05598054402aa140f0705806cc0af201910adf405460bbe1465079a843e20193052d04bf81894130e08b90afe8177c1fe208530445843d412fa031d0064851941e6a10f904c084c3417d900c9845c825f425da03ed04bd81894130e031d04f5840dc0a5a0af501e3857f40bbe0b6907f88214c111610f502b882f6c0af200c902be815fc1d420563034a82fb40df6130d04c040326174e0b7504f5840dc12fa015703128261c1c2a08b904bc8555c2c9a12fb040a81a5428ea09808058c3fc410a6088b0873814b412fe08b902ef82da40c5a062504c380f1c21ea16b102ae8132402da0293014e805a41302090305ad850ac075a0e1904a48160c236600b104be850a425d900b1845c857f40b7a12d908418469412be00e5060d80c7c1d6d00838009829ac117215fd0537825fc0bbe0b69052c8296c14ba0a3f051e828a4146e0a4307f88237410a2088b0429822241aa20a5105238058c2d660d13068b8292421ea05ed02fa817a40c52097b04c28349c1a520307068c827941a2a16b507538353c0162008308fa8396c0c2214e904c3825e4019210e706a5805442d6212af096481574039e0293014e8077c1302090300d98076e16b613690262405461fe208530445822e40bda00c90873825e412f605f504c280c1c0bbe0b69087a805440ac6056100ed81024080a095f018680766299201d88186c240c01de046880edc17b412f605f504c280c1c117213910b358076415ae01da80a8c3fc410a6088b045c817b4019210e704bc8184412f605f504c280c1c2bfa05df00ad816f4272210830b358252401ca0ad700ed82f1409de095f019e80c7c072a0355061680dec070201b3055782ae406ba15be8064c2b142afd00838537825fc0c5200b10445822241fe208dd05248004c0bd20d27068c834542d6a0ea706a7817b414d608b902ef8296414b60a5d051f828f4146e0a43052880324061a0151056282b8c0105015184288214c02a20d4a8186c2da41fe208530445843d42d62055d014980a74057e090280a8c3fc410a6088b0873825f4117212ed056b80fac0bda097b02fa82614060e01db00ec80afc079e0150815fc260416b6019e80a8c3fc410a6088b087380fac12920ad700ad817b412f605f504c280c1c0bbe0b69087a80544297a0b5b097b838640b06142880a8c2524130a09170a608054203b7094902f6825ec0bea09850183817a41206048309b9800c42982098101e78076c126202958a1f80c8203b7091700ed822e203bb090300ad825f411720ff104298222c21ea0b950a6784394251e09308064c25f414de097f0314802c41116088907f8823741492001302f48349c1a320d150b5a83a9c1a9e05ed04bd817d4130a03070535822e40bbe0b69052c8296c14ba0a3f051e828dc14860a510429843d410a2056302b085ac4019210e706a584bb402ae03eb056b8252403b20903024184dcc006209170a6082604079e14cf04988076e297e0b51097d40766129216b104c28190c130214bd01e78245c02a303e10722832c405c500c98537825fc16d20629005883fc410a6088b087a829ac117205df02b185ac40ac2001302f6825ec0bea09850183857f414b20a5d051f828dc13da0ac5081b8020c028e03ff00e78257c03b603570191805f402a2097903098261c07720df301a38191408ae09028058c29bc12fe001302f6829ac117205df05b48296414860ff104298222c21ea052d0297815b4182211f704f68020c15ba0d9d01ff82b8c163a05070481813ec09a1008384bf82da411720ff104298222c21ea139108ec8252200270a6f04bf829ac117205df05b48296414b60a5d0521829441fe208530445843d4002610e700588240c010600c9014a80a742d6204fb04c0853ec0aba07510629818b4254a015d82a0825f201930a6b0537825fc1fe2085304458294414ba0a5b052c8004c21ce00b10481803bc010609eb081b825dc117215fd02ef82da4147e0a3d0514828dc148608dd0428822241aa20a4700b185acc1a260d170524843d4057e098700ee84b540ea20c530316817ac1a5209e500ec81154272203eb059e8501c1792142f02738257c08120e5b00268378c063e14e304bc80d2c034a00c901a08030402ba1427018682b0424ad01d982f5822e4122e065b05ab84bec03b102bf87f88214c111610e704f5840dc117215fd04bf8177c16d212f5094f81cfc208a097b04be8314c165613070a1781284057b030f04a4407761302097f07f88214c111610e70481803bc13d61037045c857f40bbe0b69087a80f0403ba02bd0b3582f2412be0021095d8538c0e9a06ff00ad811d40abd02bd84c080f041fe2085304458439c13d6103704818518c126215fd04bf8177c16d210f5056980fac15ae0ad901f68252412f6030f08c081284122e129905a8825e4292e15ab04af825f409be141e80eec26040782097f07f88214c111610e70481803bc13d610370a31824c4117215fd02ef82da421ea11fd0a03825ec15a603eb056b82b64090609490187800c409420917094c82d4412f215ab07558077412f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x98701e383854117215fd02ef82da412fa031d097680fac07da094904bd846cc0ae212ef01a382f6c0e9a083501ca80dec1309015784bf83fc410a6088b08738240c01de00b104f5840dc0a5a0af5045c8177c16d2062d03128261c078e0e19059f8055c126216c9086d8182c0afe034b04be815e4103e0c8c80abc25fc16d20e19059f8240c01de) (ReplayFast.packedGroup 1 0xa8c2da40c5a062504c38385402ae01910305825e402aa01510a728252412f6048300188245c16ae146d04c040646120600ef04f5840dc0c4a))))
def a18 : List (Nat × Nat) := [(9,0x3301920c003c810004201d), (65,0x6f83741920c003c810004201d), (79,0xdf064830015208603c810004201d), (88,0x1be0dc06683241800a004301e40d206002e0100030014), (100,0x7f03681ae0cd06483001600af054028013c09c04282000f207403401800b805502801000780350180060028008), (168,0x3841be0dc06c03341920c406002a014009c04c823010c08503c81a00c005c028012408003c01c00c005201800a0038010007), (174,0x7203841be0dd06b03301920c70628300080018), (236,0x3f01d20d806483001520a004e026411008503c81d00b805002000f0060018), (237,0x2000f107403401800a903f81c00de040), (238,0x7483601ac0c9063830015a0a8050023010c08003c81d00d004001c00c0030007), (330,0x1e00e106f830015008003881a00a004001c00bc052007), (350,0x1800b403c81d40aa040), (351,0x1d00e106f83741ac0c906002a40e0040)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75b045c8177c16d20ff104298222c21ea09eb0562840dc01de1407084185a4415a60ad7056c80fac0046097b026482524062a015b01bd802ac056202b306ea8245c1986016985a8824c201df04ef026f813cc29aa09028072c0bac117211f7007284e44210609490277813cc17a609028072c22e40bbe0ff104298222c21ea0c1100c58257c23ee02f5017b80bec076a074304c381d541302074d04c281d6c16d20ae3020083d5c12fa0d69002c800cc006e091704a48139c280e03ef04bd8080402fa01d300f3803261ca209310137802ee185e0976804fc29bc12fe001304c181d0c130e075504c081d34130a0a6b045c8296414ba0a3f051e828a4146e0a3107f88214c111610f5004f805a40532016d0481813bc280e108300558304423ee125d002c82d541aca0f5f048b402ae1206098104f582b1415ae0ad9081b8119408c200ed00118077c17da091706be83ab2013f075504c081d34130a08b902ef82da4147e0a29051b828c414860ff104298222c21ea055d02af8056c00b609eb0562814b4251a1465056c840dc0082095f0481859ac004600638026835ca00b708b902ef83fc410a6088b087a82da40abe055d03a18261c0eaa0981051b828c4182211f704f685d240a860ae3099d825f412f21391084180974058e09490277814a41206003706af4016611720ff104298222c21ea090302778010c21060ae10232401061fe208530445843d412ee0c2f00cc805b40ab9003984c0828fc147a0a4307f88214c111610f5070382f0c17820dcf048b825e412ee139704984004e14de097f0535822e40bbe0b69052c8296c14ba0a3f051e828a4146e0a4307f88237410a2088b0429822241aa20a5105238058c2d660d13068b8292421ea15fd00098010418a606310ad8818040bd2097b04c28349c1a52030701ea8346413ca0d150b5a83a9c1a9e009f08738352c0a5a00c902648157400b2139108418252401ca06fd002d8257c09b60903014e80c0418820357001c8054403a1005b84a480394130a03d504bd80c1c01de039501ab80d340702037b00e78074401560aaf055c805b415861257002d8056c1ae2001f005d825f40a7e054704bc8362c059e02c50031403be0dfa00e500ec80d0c0526031f0031c40a4130d005987f88214c1116097f05b4822e40bbe04c900ad843d40aba10e704c280f5412f603070afe803bc2992094900318008c00b200ed048b80b8402da0293014780a241f2201cf081480aa4071e0987092b80c2606ba03808170c261407aa08b90afe83fc410a6088b087a80764280e0ad7074f852f4130101df894d8114412bd01d9807281bf4067900ed85aa810b41dca0419023040166130a097b01ca80d5c1ae2038101bd8073c03a20059007640646155e12568011c10240046097c802cc016c00b2095f026d84a5200c7094907f88214c111610e7018381f5c053a0801018080d341ae200630639403be1fe2085304458439c130a03d504bd80c1c117215fd0481803bc053a019101ca80d5c06f601d100e782abc02a10191848180a741fe2085304458439c01de08b90afe80d1c0602074303ec8261c29c6031d04af8055e080a097c80a8c0e540696038101bd801ac15720ac30ba340326130a03d504bd80c1c117215fd02ef85ac40df600c90481803bc06020c5701ca80d5c00a2038101bd8073c03a200ed855c82abc158612568064c22e41fe208530445843d403b1009f83008261412f60307045c857f40bbe0b69051b828c414860ff104298222c21ea09ed0562840dc01060add01ff8100415c60ae104af825f40646009f060b8245c0162107102b2806ec130100b1881b83fc410a6088b087a80322013f0ac501ea822e42bfa05df051b8290c1fe208530445843d410a209030076813ec0162034703a281d0c0692034b01ad80b8420aa09168041c4e441e46166a8020c004c14de097f0535822e40bbe0b69052c8296c14ba0a43052883fc410a6088b087a8020c0c5a062504c383854013e0ac500ab85ac400820903027d80a7415c60bf309c8830ac2cd500418528829bc14d60a5d052d829640026008304bf822e40bbe0b690521818b40c4a0987070a8027c02ae09ed081b8153c078e15fd07238257c063e015104a48033c0082108300c882b8c09f5004184c2825240612097f031681bf42bba034305ad80e54069a037b00548198400820043048b8077615f60cc280c8c5ac411720ff104298222c21ea1407084184fdc24ba0b5b04c04054614a20a6f05358297414b60a5900098020c12fe08b902ef82da41486062d03128261c1c2a009f00ab85ac40a9e098504f683fc410a6088b087a84e4409c60151057182b8408c6050702644055e12fe0b69045c8153c130a0ac502ef8290c0c5a098701e3828fc147a0ff104298222c21ea00b107238257c063e01570067813c4079a01dd04a44055e130e097f045c8177c1c8e095f018f82da40a9e098504f6840dc0c5a03c70afe8222c10a60ff100ab8064409c601dd89ef82604271e14cd098c824c20323098504a480c241df6039501a680dec0152004100218245c16aa0afb0a504055e117205df07238257c063e09ed081b857f402a209490184800dc23aa0efa80a8c27b4206e0ac5045c857f40bbe0b6907f88214c111610f509c88421415ba0ae304bd8305c060e0917001e803262676136a8058c27b4206e0ac504c380f1c117215fd02ef82da4147a0a37052183fc410a6088b087a8240c01da00b109c884ff41b3a03ff057184e1c2e3a093101378245c006604cb09c181bec1ead00b184818574c1291009f8537825fc14d608b902ef82da414860083031681894130e03c70009857f414b20a5b052e828fc147a0a29051b829441fe208530445843d421ce09eb057a814b4206e00b1004f8240c01de015102b0815740df612bb04af82f24234e03eb04bd8252409060c7108d9800c40696091708d7807741262060f030182d440191015184bf83fc410a6088b08738240c01de00b104f5840dc0a5a0af5045c8177c02a1) (ReplayFast.packedGroup 3 0x326147a0a3705188290c1fe208dd04288222c10a6088906a882944148e01630b598344c1a2e0a4902ad8032413d6169105698014607d6103704bd82524062a0e9301c080dec1bbe14c5002880d74055602b3092a825dc1d2a10868064c0bd405d602f7017d80ed412060987045c83fc410a6088b087a8304423ee018b06e98257c12fa009f04a480fbc12f601470100835a402fa01d300198079c01920916804fc033417a5005b8537825fc0026098303a18261c0e9a098503ad81d5414b20a5b052e829ac147e0a3d0514828dc14620a4305288027c0072019900728016a033302eb01c981d0c130e075504c081d34130a))
def a19 : List (Nat × Nat) := [(9,0x1920c003c810004201d), (17,0x18009904b810002e007), (28,0x2e00f0064830010007f03e81a0080021), (32,0x2980e806c03401980c906001f40e206902e014008000c), (40,0x36285f02500fc07803901a80d0062030015009904a823010a08003f81f40e206802e016808003c01800a4010004), (44,0x3e41d00e1064830010e0400140094030005), (45,0x4041d00c9060010004201d), (49,0x14d043011806e02900b0038010007), (65,0x1c20dd06a03241320960490210030014), (79,0x9402a00d003701a80c0052005), (85,0xf0074030017009904b825411008503f81f40a004602000a001c008), (88,0xd8068032418c0c002a8114080006), (93,0x2980cc06001f40e205c028011008000c), (100,0xbe05c42500fe07e03e41e00e907203601a00c906002e015009904a82000fe07d03881a00b805002481000780290108074030014), (118,0xe806202b415209904b822010a028), (119,0x12807c83001720990340100060007), (168,0x7030bc83f015008003e81d00d006402e014c07803801800a4010007), (171,0x1800b704c825c0ac040), (180,0xc005882b408002e), (200,0xe0607203681a80cc045), (236,0x17808082e410007903a01a00b0035), (238,0x3f01d80cd06002d01600ad052027007802c), (388,0x17c07e02000fe07d03a01cc0b803c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5b052e829bc14620a51048b80ac400a2004901768009409ce04ef04a483f8412050025802480e4c122e02b104bf822e40bbe0b690521818b413060a37051881c04280e1083002985a9c0b46037d01bd825ec06d6002504c340146122e02b10019823741fe20a490537825fc16d20a430535822e400720c5302ef818b416de0d27068c834542d6a0d0f0685827841a76001304c18296414b60a5d051f828dc14620a5104298222c21ea0851044482dfc00a207010a038420c0e060b91035b81ad40d660b3d02df813240aba097b061584f2c12fa015b010083a9424f210e504c38101c0dc6061701dd807bc00b3039101bd40146122e02b107f88214c111610f50273813bc00a20949048180a641c02055d00d3814ac00810049848b80ac412fe08b902ef82da41486062d04c1828fc146e0a3100248014c09ce04ef02798252412060e0100188069c016a00410054817b4062a097a8029c260c117205df05b483fc410a6088b087a81c04280e1083038185a9c0b460bb104bd81b1c07d60c1108fb82b8c273e055f00b880a6400b210708024c245c0562097f05b48290c11720c5302ef818b416de0983051f828f4146e0a3107f88214c111610f50029801440e021407038185a9c0b460bb104bd81b1c004a0b3d02df80fac130e1557060880cc41d32018b05708012c12be141104984009612fe05df04c1828c4146e0051038182da414860c53031682dbc1fe208530445843d420f20613030c8186c12fa09790599814d419920733036c8257c24f2004900128304405960ae3075f808040abd0051848b8139c00a10053848b822e4272210830028c252409de04f308bc8240a0093097d048b8260c009204170273813bc09e6127904a48240c21a6003708fb401261262051904be8260c11160ff103818332400a2110c8019c29bc12fe0b690521829ac1172003906298177c0c5a0b6f00098260c14b20a5b052e828fc147a0a29051b828c414a2088b042983fc40c8e0641031c818fc1302003300248245c00b6098507608381c009602d704988261c0d021079030c825f4166605190a4f8014a00b7064104c0818fc0c8e08b904bf8222c10a60ff102fa825dc056a033101738261c0096129f074481c340c32093104be814640d020053839b81bac0dae110d08418014612be047307958501200930a510521828c4146e0a29051e828fc14de0a6b052e8296c14b2001304c1800e40066064104c0818fc0c72064704bf82da411720c5302ef818b416de088b042983fc400920985002881abc0a0a1391027381c1c167a0b3309d980f641c8a0651019884434130d00518537825fc14d608b902ef82da414860039031682944002609830518828dc14520a3d051f8297414b60a59001980124130a05ef04bd817d412ee064104c0818fc0c72064503238222c11120ff1046e8292418a60b6f0693834641a2a16b507538353c10a610f504288014c21ce0d4b002d82b5c15b200b104c384a7c2716061b0752825f412f2056101008050427f6004b0028824c20163098504c08240c11720331033380ad4013212fb059e8185416a2108304bc824c409be04f30163838a412bd009984c28222c10a60ff1059984044276603d907fe81a8408de10e8802dc26140c820981031f818e40c8e097f05b4822e418a605df031682dbc1fe208530445843d4280e166b05e481bd4167a0b33080884a4c276603d9094f83914066209868029c252412fe08b902ef82da40c5a05ef04bd819141206064707f88214c111610f504f682b1424e2103706158051c076614668028c25240bea097704c08240c16de0ff104298222c21ea004b002880b1c06620979033380ad40c2a129909478404418220cd30a2e83ff200a30b5104818222c10a60ff104c383a240e1a068102358146400a100498320826040c8a0903031f818e40c8e097f05b48290c11720c5302ef818b416de0a3d04458214c1fe20ec10025824c416a2004904bb82f0407760987030c81a041666046b028c8527c00a304970a0281cdc15fe06d700284012612fe0b69045c8314c0c8209810025824c416a206450481818e40bbe062d05b783fc410a6088b087a82bec04de128f087384bec12f20b33016380b3408d60987083c81464009214050028c32d412bd004b816480b2c05c9004984be819041302063f031c82da41fe208530445843d40a2e129904bc84cd4058e02cd03118527c1b5d00338320826040c8a09030323825fc16d208b906298177c0c5a0b6f07f88214c111610f5017c80bac05da02f50019827ac206e00ef0a038420c2d220ad901f582cf412f60949059983a4c009a004b05018014c12be093102028145c12fa004904bb84dec130a0051094c811ac12f21405099a80b341cad0051875c8245a009309eb081b82b141fe208530445843d40092129908c28245a0093097d07f88214c111610f504bc84a1c007f02010a07400ce05d602f70320826040c8a0903031f818e40c8e0b6f045c8177c16d20ff104298222c21ea0c1108fb827b40316095f004f82524272213fd027382cf415c6097d0a0382ccc07de097b0058835a40066003f048b813f40092097700ca817f4017602b7035784ecc07b10049848b80bbc05f20b6907f88214c111610f50137824c401ca004904c38184c0c360979016584034013205610238815ac1ff9003980098260c14de097f0535822e40bbe0b69052c8296c14ba0a3d0514828dc14620a4307f88214c111610f503a681d540eb6074304c282604130e005b0323819140c7e06f9001c8240c280e108301c980bac05de00c900288304423ee09ed00c582b8c12be0561004f84cec12920d6901f7800cc24da09170137803961bd209308028c240c13020985045c83fc411ba085104458214c11120d5105288291c02c616b306898345c149209eb0b4882b4c15b200508064c29bc12fe001304c181d540eb6074d04c281d0c130e005b0323800e405d603930535822e40df2140703228240c0c7e098102ef82da414b20a5b052e828fc0191) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb6f04bf822e40bbe0b6907f88214c111610f502ae8157c00a205fd01818057200a3097f05b4822e41fe208530445843d40bda052d060882b8c23b1004182778240c09ce094907f88214c111610f5017b80bac00920041014c815740a5a052f06e2847da009304ef04818139c129204f3007782f4c206d00258019800e4002609830535822e414b2) (ReplayFast.packedGroup 1 0x5ac27b4009a0475083c852a4003e097c8058c25fc117205df05b483fc410a6088b087a825dc0bfa00bb090583d5c23ee005b82678023a00a3))))
def a20 : List (Nat × Nat) := [(18,0xfc064830015807d038810004201d), (25,0x1d20c9060010004201d), (28,0x2020c9060010004201d), (31,0x148034015c0aa04f0268124010007), (32,0x2e20f907403601a00c906002e413207d03881700a00400180050018008), (36,0x9403e41800b904c81a0080030), (37,0x3841be0c003881bc08002f), (40,0x8003f01d00e406f83741920c004e01800b804802000d4030014), (41,0x4001f80e807203841ba0c906002e00fa07803881a40b804000c0050018008), (44,0xab83f010007d03a01b00b803c), (45,0x4001f20e106a83401920c704c82140c0018), (76,0x2000f907603981c80da06002b414809e04e01f008002c), (88,0x14c08003f01f20e806e83681980c906002700fa07103601800b8050024810003000c), (90,0x2000ff07083241800a805002640d0060024810007003701800a401c007)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d70520828f404ba0fe709b480e64067e02a10b38833e413a5007f858282d941639007d81ef80a7400fe007d01718061e05d6105880c1c061c030613ef06794072e10e2086f045382294132e08f5047b83474209a09e508808353c1a9a0ac50732825c4130a0c51077885274128a00550a054070e039601c300bdc05ec03e701f900f9404060c5a0633053983df201fb08d904248220421d600fd008084e9412590205810282a8414e602c3812783eba057f03cb098840ade16a215c8815ac1b7c09ae07068159c2bdc27e902b185a6851041b55014b80a58284426f20f8e8157c2d1c07d60b19058482b24158e0acb02c483a5c210211ab0a4f83da4093a04fd05ec40aae16f20b7d076440aa6262e09bc814cc1354080e04228149c29d419de0f148015c0fd407d6002a8147c46a408c20b970263812342cb5028985b18182c1cb60fb507d64001e000e0e16811cc2d040a2206228100c2d2c09da05e303ef8108203df07f900f3c2d64180501df8b458232202eb09af044f82274132608ed047783ccc13ca110106a7821a410ce09a10746857ac23fe017504de857b41cb611bf08d04075e0e9e05ef02eb820440c5901d383a383c6a03a3080b0b634073e12820b5d034d406b616ce0c4c80d3c31140c5d01a582f782db40e92080f04098474c2b8501a185b4817740c65019f85088052c1e59019985d281c040e0e019585c382e4c03270bb50874405f611ae08d90592824cc164e116904f18350413c20d3b058f834e41a6e0d0305268292c22d60d428005c08e4062a000b065c404860a3601210498401e60ece076503c081dfc0f0e007903c44024e0ea20659039640236169a05d90670402261116085307f88147c12e90073850a82a74150a008900398022c207e0d87017480216011a00848045c2854153a0093004580ba402e302ed004240226142a0a9d004480bac0356016d889f8021202bb0a9d053e80b2c1442103f01744053e14360cf3074d4051e0d4a0145836781c2202870aa101eb839e2028305cb08c8401ae00d609028077c15cc0af60a1500a083224032601ad00d04038e0bba0839074e402d62672002780058075c004d009983278148200a30b370020c15b42d95003980a78051c0ab9003383558302200630a29051b8009613da0d728009c29441116085307f88290c14620a370514828f414de0a6b052e8296c14b2097f045c82da40bbe001304c1800e418a6062d05b7800cc004a098502fa817bc12ee097b002080504006209eb0562840dc08ea005101f582b6415ae09490264802d4210604ef026f813cc1206095f00268038c12fa060f02dd8151c0e16071d035881aac2b4e0099048b40396009a14e306b7805c4039d00e3848180134003e04b106bc8151401930feb048b402d613d6103704bd8260c167a05bd00118106412fa1293038081c0c04020cc9037181ac4130e008380e7838542605005184f5840dc158a097b04c1822e40bbe0ff104298222c21ea14070b3582f2409de04f3059e8008c12be090309498013429c605bf06b7805c41b5a070a8018c25fc117205df05b4818b4130a05f504bb817bc12f60c5300208050416de098307f88214c111610f50608847dc0106157f020182cf415c6097d05998158c0402121f05c182dfc0d560b8d02a981c2c0e02138b030d81b6419b604e70277825e4122e09490481814d4006213808020c22e40bbe0b6907f88214c111610f502af802d41fe208530445843d416d208b902ef815a40ab900258019829bc12fe0a6b045c8177c16d20a43001c818b418a6001304c18296414ba0a3f051e828dc14620ff104298222c21ea002502fa817bc0e3e070b03808139c1292004102ae8157c0b76097d0983849c41821004182778240c09ce09490279825ec12ee00ab00a08245c0a8a0299005d80694009100258019829bc12fe0b690521829ac1172003906298177c0c5a0b6f00098260c14b20a5d051f828dc14a2088b042983fc4004a004102fe806f41292005100718132400b6097704c08304423ee054900a18032201c7097704c0822e4028a053302cf8304423ee117f0064c48140a1a019e8028c25fc117205df05b483fc410a6088b087a815740a6200508020c22e40bbe0b6907f88214c111610f502f6801040aba055f0296802d618220ae3004140106130200b1048b817b401920b6f0020802d20193098104c1822e40bbe1091015f402d612f60949018a82604130608b902ef82da41116085307f88240c015600e3006681c042106070300298257c167a05bf05c882e2c199204c9073e8261c016705810aab402c616ae0f9a8055c0c5429860fed00b8805b417ed0053838081c0c176206c68020c25ec13020983045c8177c272204e703808501c0e0616a701f5816fc23ee097d015f8067c028e0201048182d5c0077003d048b40096006608dd07f88292414de097f05b48290c14d608b9001c8314c0bbe062d05b78349c1a320d150b5a8343c1a1609e1069d8222c11120ea706a78004c13060a59052d82974147e0a3d0514828dc14620a510429843d4004a003b03808501c210607030b538168c0b7e097b02fe825f4008203eb035a8304400a6026f057182b7412620f5702af84184009602010760802a605f601ce8020c22e4210605bf04be825ec17620b3d04c185a9c280e05df05b483fc410a6088b087a82144111206c7061584f2c16fe0b910a04849e41a9604c907c98080419920407037183a8c21ca098708308185c253203bb0055807bc12620299017e8373a0077097f05b4822e418a605df031682dbc1fe208530445843d409ce09490020800ec0aba00510298814ac0bf9003b845c813bc120604e704a4813cc12fe05df05b4818b418a602990024802cc016202af015880acc05860977057d817b412f603150054854bc007611f706618530416a203210498402c6117204ef048180a64009201a501c48137c12be04e704a4813cc12fe0b6906298177c0c5a0b6f0058817b412f6031501be80dec2a5e036b081b802d4130d) (ReplayFast.packedGroup 3 0x2c7823e85014058b0b970b2e40976158a067703a383bfc2b0a0ecd06cd82c340d361583023e818d42cba140480e5c29fc12520a7904a282a0c130a0a8504eb82914114e0871047b827740a26067703a383bc4286e0ecd08ae813ac18860b770ac285624161a0159832b81a6a014315fd04b88035c148a0a8504eb829e4128a08f704388229c223a0a7f049482bcc00fe09c10b1280134158a09eb054182614145608a504cb823d41a3a104d04f2844041a9e086f07408007c064601590a0583aa41aea0d710a4e803041fa2025d04ee8072c1dfe107306cd8256c068200a102758539a04bb08a704528265c11ea08f7068e8413413ca110106a7821bc10e20e8105158270402b20d71054182614150a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15f00aa82fe4134605d309db40b2e150a09d70541826141fa20ac500e580c7c01ae16250026857f4148a0a7904a2823dc10e208a7088e829fc12520af3003f8270414820a2b051e82294132e08f5068e8413413ca110106a7821bc1d0202c901e381d7413a60fe3012980d641aee0bf907d580084002e02a104d18174c24f902c9834c8149c0d36) (ReplayFast.packedGroup 1 0x2cb818f8035c0eba09d303b082bcc14820a3d0453821c411ee111d0afe8028400fe09cd04e080b2c04a6))))
def a21 : List (Nat × Nat) := [(3,0x11804c01e40aa0380100064010005), (5,0x7e02d010007d03601840aa03c01c00d4048019), (9,0xc9060010004201d), (18,0x53408c02600b0038010007), (19,0x15504c01600aa03801a8080032008), (21,0x11805a825410a038010006402c008), (24,0x29a046013008402c007), (25,0x7e83e41e20e506c0324170078), (28,0x7403601a00c9044015408a005), (29,0xd406002b010807402e01600aa04402000a4028005), (32,0x1ba0c5056027011a084), (40,0xdd06282b011a084), (41,0x4001f80f907403901b00d405c02d00f0074), (53,0x12806002a00d004001c00c004c008), (57,0xac04001c40d806802680e005e02d0148090040008), (60,0x4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b03501a60d2066032c194), (62,0xf005401e40e2050024810407a03001680a401a008), (63,0x3c419e0b00578280118088), (65,0x3841be0d606a01fc0ec07402e01600ae055023011002c014), (66,0x2580ac03781b006002f016809c04800c), (68,0x3a01b00d00630300090040), (69,0x5602000e206c034013406002f016809c04800f), (70,0x3841aa0b805a826412c088), (73,0x7e83e81e80f1070837019a0bc), (76,0x4001e20eb074034015e0ad), (80,0x1f80b6050026410a07c03c815c062029), (84,0xb883500e805c02c0154088014), (85,0x1a80c905a02a00fa05c02a812407003501680a4028008), (88,0x2000f1074033415a070), (89,0xfe07783841be0da06b031c13c07f), (90,0x6a02600f205c02c015408803801a8080032008), (100,0x2500c005602a008003801a80a404c008), (113,0x7c83c41c20c906202200f2071), (114,0x3501920a804301d00b8055024811808803801b80c005201600a0038010007), (119,0x7603701a00cd064031011806c03401700b0055028012405a008), (126,0xe805c02b815207d02080f405c028), (128,0xb004001c20dc06c034014008002e01600a0019), (144,0x1800bf05b81fc08003f), (160,0x6b835416a0a904c8258110018), (161,0xb003800fa07103081600aa020), (162,0x8003e41e80f307402e016e078), (163,0x8003e41e60e805c02dc16a078), (165,0x6a033010807403601700b00550268090028005), (167,0x6401a00b0057028012406002f0100030010007), (172,0x8003c41dc0e506802c015a070), (174,0x2000e206c034013c09a02f01680a4040008), (182,0x2e012c05602000e206c034014006002f016809001e00c), (184,0xb882b00d803001680a804800c), (186,0xa404001e00e106c03301900a003801a00c0058), (189,0x6b03200bc05802b81480a0049023011002c008), (190,0x2d382b813a02e), (193,0x2920c005402000d005002080e006002d014808001c008), (195,0xb882a00f204902080a4048008), (201,0x1f60f707503981c80a2), (202,0x1f60f707683a81d20a2), (204,0x10007d83e41e80ed06c02e0144078), (207,0x8c815409a0350148050010005), (208,0x4001f20e106f03701920a0), (210,0x3fc1fa0f107083541820bc05482880c2041), (211,0x4001c20de06a8340140060), (214,0x4001c20de06c035419a0a0), (225,0xd606401780ba05802b81540a0049023005802a008), (229,0x3f01ae0b6050026410c07e03e00dc062029), (231,0x8003b81d80d006082b80e002e), (232,0x7903841820ba05b02cc0c2041), (233,0xff07883ac1a00c105801e40d2029), (235,0xfd07c83841aa0d006082800f2041), (239,0x7803601aa0c105a82200e0018), (243,0x3e41920c10548298110028), (247,0x7c83241820a905302200f2041), (249,0xa483580bc05802b814808c016), (256,0x7c832418209904b02200f2041), (258,0x16004001fc0fa071030815c0aa019), (284,0x6f83681ac0ce06082fc16e05e), (302,0x3fc1f00f106082f816c0b005782b41500a205002140e004001b80b8052026), (324,0x8c04001c20d706782800c0038010006402c008), (327,0xbf05c02c015a0ab054829011008604280dc050026), (329,0x3000f2061028010407c0380180038018008), (332,0x6c02dc16a09904a0220030017), (340,0x3fc1e00d706482bc0e004e), (341,0x1ec0f4079836c1960b2), (343,0x7f83b81cc0e406783181700b705a82b41480a104c821409c034), (344,0x4001c20dc06482640e0060), (345,0x3701780b5056828013a099), (346,0x8003e41e80d806b82dc16a078), (347,0x2ec16a0af056829011802c), (351,0x1e00c003f81c40d005002080e005e020), (353,0x2c008003f81f40c205802b81540a0020), (354,0x1d20b6054029c10c026), (355,0x7703b41d20be05e82d815e0ad054021805c026), (356,0x10007883b81a00c105f02d81600af05682a0140086038010005c026), (357,0x4041f80f807883b81a00c105f02d81600af05682a014009904281fc0f807901b80c4052007)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a704528265c11ea08f7068e8413413ca110106a7821bc017e09e906a582514169e111d09f1804ac1e0609dd057f8569413660e4304f5857f4147a00db0b4b80d64050a00d707e883f3c09da05e103f18327c0a02041f03198179c22ea095a806bc2a0c130a0a85053c82514148a0a7f04948275c169e08f704388229c223a08a504cb823d41a3a104d04f2844041a9e086f04f48352c27c60f0304ee80f0c0eba00e104b880c7c15fe15a504d98035c2bfa0fab019f8268c177e05df097f805341f3d012b84a282bfc13ae09c1033d81624023b0ae507804036e046e024907e282712017f0a8304c282a1413ae075d053c8251401c209710afe823dc10e208a7088e82d3c14fe09290522828f4114a0997047a83474209a09e508808353c10de0d4d073282b1415e600a1003f82734138205d107da8072c0786031f0067801341402002102768005a009b027f01ac825c4009a00d70afe823dc10e208a7088e82a0c130a0a8504eb828ac147200bf06bb8527402be015507e88268c276e033e8067c17441f6a0633012485a5a01830971006b821bc114e08a504cb823d411ee0d1d08268279422020d4f0438827b41cca0a7904a282bfc1506098505a7829fc12520a8504eb82914147a0a3906a88180c0c1e0b3306218542c15ee0523057382ba40dfe04f506988001c1bfe09c4805bc088c13a500a38520828f413820e8303058188417de09d2802ec1d840eba0fe304e94015604a6026507da8274a005b08a70438823dc15e610e70200821bc114a0997047a83474209a09e508808353c1a9a0afb04d982c4c13a6111d052082914147a0a3909248118422360c0d0231825c40902043104a28256c1b3e0453057280c7c0d3a011d09b484c6c2756150306fe8172c26be09c4800bc2764063e00670487813ac14560a45051e828e4169615fd047b821c4114e111d0b1282b1400aa0d9b077983bbc281a005d021682b5c12b6092908ce8033c14ee0a81000b825141ada0d7506b8811241de2002d0060857ec0146076108494015613b2031f00338243c09d60b4b0afe823dc10e208a7088e8589400aa00170010851c40ba205d304ad8274c023e00cf01e18402200ab09d9018f8019c121e0a2b0522828e4169615fd047b821c4114e111d0b1282b1401b60177008f835ec016e005503b0804ac03f300e104a2405de0ba6064309534047e14820a390127402de14560a3901a8835ec016e033e806dc2904147a0a3904ec857f4059209d301e18036c16d60b6504d183bf41381011b814183f8a01b709d901648274c078600670487813ac14820a2b0522828e42bfa08f704388229c223a162505628036c0ba609a300bb80d441af60db7094584a8201b709d901648274c0786031f0520828f4147215fd068e8413413ca086f0453821c4114a0d51047a8265c11ee02a100fc8046c023e00db06db82fe4069203590125800b420a20a5f089240b2600ce090f027582d2c13b2075d05b681744024e02a101e1804ac2609012785228049c293a05248010c0084002e04208150c2764063e00670487813ac14820a2b051c857f42c4a0ac500fc8036c1b6e0ecf01a88017419be024f80bb8268a03f300670487813ac14560a45051c82d2c13b208f704388229c223a16250562831ac28e2128b04e28256c061e14c6800fc243c2c4a0ac504e68007c049e11f300fc835fc00ba0cdf05f483a6c1345006785158291414720b4b04ec823dc10e208a7088e85894158a004d006b82a1415060a79053f8019c13ae094504948274c15e6075d05b6842ec01c200a104e68072c0ba20fb5018f83aec0c5a060307118149c1d0a0515059a83b3c00420287800b8109201c30b4b07574019e14f2094505428275c150600e103ae83abc148a0a8504eb829e4128a08f704388229c223a0a7f049482bcc00fe09c104ec8035c2bfa1625056280284139a01cb01e180c7c00ce09a3014e83eac0367035108244019e13b20ac50050827340396031f01e182914150a09d7053c8251411ee087104538447414fe09290579801fc1382025300708174416da075d006b8290414560a3d051c857f42c4a0067019f80d5406b2158100d985a5c0042001709b480924210604250319813ac07ce0603064f800a200cf09c10129829fc12520a7904a282a1413ae0a41051582914147a15fd01508019c25ba06990058827140cfe09b300d9808dc04ef02870b4b40386148a0a8504eb829e4128a08f704388229c223a0a7f049482bcc00fe09c104ec8035c2c4a004d0520828ac147a0a390afe82b14019a0b6b007080284139a01cb02e98094c0786031f07f182fe41aee12ff001084b6a01c30a8504eb827642bfa00cd05b582a0c01ae0a410515828f411ee08710453844742c4a0ac506668136413ba025301e180c7c1fc60bf9075480a84053a10d904e640336148a0a8504eb829e4128a0a7f049482bcc1506098505a5823dc10e208a7088e801fc13820a41051e8268c019a050f0765833341fa2095b04ee8276401c2025301e180c7c053a0bf88066c2914150a09d7053c8251414fe0929057982a0c130a0b4b047b821c4114e111d003f827042c4a004d056282294132e08f5068e8413413ca110106a7821bc1d02027704ec83f441f9e04ed028a8144c0a0209dd04ad8033404f6001f07c48273204f702530520828ac147a0fe7076780e5c2581027784d182914150a09d7053c8251414fe0929057982a0c130a0b4b047b821c4114e111d003f82704158a0a41051e82294132e08f5068e8413413ca110106a7821bc1d02029d0050805dc139a028300e58088e07860fe28014c5894009a0ac5053f824a414f20945054182614150a09d70520828ac148a0a3d045382294132e08f5047b83474209a09e508808353c10de08710740835440592075703b081d1c0eba09d904ee8274c01ae02cb06988005c04460029013d835b419f20fe3013b827341e7e09c08165c2a1413ae0a8304c28291414f20945053f824a4158a1625002680b240eae09d903a380b2c13b9) (ReplayFast.packedGroup 2 0xa7904a282a14169a08f704388229c223a08a504cb823d41a3a104d04f2844041a9e086f04f4827ac006e0d4b057f8390c1d0a0b6f0158818b4134605d9006d405361eee09c4805fc57f4148a0a8304c2829fc1252107504ad82d34017e0c5300d3827ac006e09a3006dc2714053a0f76806bc2914150a0a79053f824a41506098504eb81d7410e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd1d08268279422020d4f0437835341cca0af300508019c2176007f04e68397c138205d1056d8057c02aa056104d1400de017e15fd052282a0c130a0a7f0494841d412b6) (ReplayFast.packedGroup 0 0xdb84528265c11ea))))
def a22 : List (Nat × Nat) := [(11,0x7e03e01e20d7060826410a07f03e011806e031), (15,0xfc078835817008804281fc0f807903081600a004601b80a001c008), (16,0x6c02e014009904400dc02e007), (20,0x7e03b81a00be05b02a014008503e00dc062029), (22,0x7f03f01f00f107403801ae0b805682a413208d04001fc0f80790380160062028), (27,0x8003f01c20d005e02640f807903000c4052005), (38,0xb083f01b00d005b026410c08003e01e40ec04f01880a402c007), (42,0x10007e035c1a009903f81f00be04f), (46,0x2c010107e03c418207f03e016009e020), (51,0x1f80f8060826410a07c02300dc062029), (81,0xb003f01dc0d7068021c0fe07c03c816009c031), (91,0x16007e03800fe07c03c816009e020), (95,0x4001f80e106f034013207c03c8180062029), (96,0x4602000fc07483841be0d706802e816c08703e01e4062029), (102,0x7e038019009904281f00c205802300dc062029), (103,0x16008003841bc0d7068028013207f03c816009e020), (107,0x1f80e106f034013207c03c8184062029), (109,0x2000fc07c03c41c20d006082f016c0b005782b41440a004c824811408803e01e408003701880b0052004), (112,0x2000c105b82bc132040), (141,0xa4838010007f030816009e020), (142,0x4001e20ee06382c015e0ad046821c0e002e), (143,0xa403f019007c034016008c031), (147,0x4001820b805b028007e031), (149,0x8003f01bc0d005802b411a08703e01c009c02e), (166,0x7e035019008403e01a00b004901a80c4048005), (187,0x3c41ae0c905b82c01520a004c822010a028), (217,0x5e419006802c013c092007), (252,0x8003f01820b704c81f008002e), (273,0xb003800fe079030816009e020), (315,0xa781fc0f206102e016009e020), (317,0xe006702d810c07f030816009e04601f00e006e0310130058010007), (323,0xd8050026412c09404400dc02e007)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x1b70fcf04ec829e4128a00e104b8829fc12520b6d05a6823dc10e208a7088e8291401b5
def a23 : List (Nat × Nat) := [(109,0x8003f01e20e106082f013207c02000c4052004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 3033 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 3033 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 3033 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 3033 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 3033 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 3033 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val) < 3033 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val) < 3033 ∧ newAt (outRef (448+i.val)) = (448+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 29, outRef (512+i.val) < 3033 ∧ newAt (outRef (512+i.val)) = (512+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 541) : outRef (i) < 3033 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 541 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 541 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 541 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 541 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 541 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 541 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 541 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 541 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 541 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 541 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 541 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 541 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 541 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 541 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 541 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 541 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 541 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 541 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 541 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 541 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 541 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 541 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 541 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 541 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 541 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 541 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 541 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 541 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 541 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 541 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 541 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 541 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 541 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 541 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 541 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 541 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 541 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 541 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 541 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 541 → wantedMask (newAt (2496+i.val)) = get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 541 → wantedMask (newAt (2560+i.val)) = get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val) < 541 → wantedMask (newAt (2624+i.val)) = get4 s24 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val) < 541 → wantedMask (newAt (2688+i.val)) = get4 s24 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val) < 541 → wantedMask (newAt (2752+i.val)) = get4 s24 (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 64, newAt (2816+i.val) < 541 → wantedMask (newAt (2816+i.val)) = get4 s24 (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg45 : ∀ i : Fin 64, newAt (2880+i.val) < 541 → wantedMask (newAt (2880+i.val)) = get4 s24 (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg46 : ∀ i : Fin 64, newAt (2944+i.val) < 541 → wantedMask (newAt (2944+i.val)) = get4 s24 (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg47 : ∀ i : Fin 25, newAt (3008+i.val) < 541 → wantedMask (newAt (3008+i.val)) = get4 s24 (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 3033) : newAt (i) < 541 → wantedMask (newAt (i)) = get4 s24 (i) := by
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
        · by_cases hp45_46 : i < 2944
          · have h := newPg45 ⟨i-2880,by omega⟩
            rw [show 2880+(i-2880)=i by omega] at h
            exact h
          · by_cases hp46_47 : i < 3008
            · have h := newPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := newPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 9008
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-9008 < 541 := by omega
    have rr := routeEq (i-9008) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 9008+(i-9008) by omega]
    change Replay.Sat f (wantedMask (i-9008))
    rw [ne]
    exact good _
